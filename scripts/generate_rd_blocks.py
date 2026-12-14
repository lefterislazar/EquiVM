#!/usr/bin/env python3
"""Generate elaborating Lean RD summaries for EVM basic blocks.

Each output is ordinary Lean source: every summary starts from an ``RD`` cursor
(`Reasoning/Reach.lean`) and stacks the framework's opcode steppers.  ``--shard-size`` spreads
summaries across independently importable files.

A summary is stated for every fork from ``--min-fork`` on (default Dencun): it takes
``hF : Fork.<min> ≤ fork``.  Deterministic blocks state their exact gas counter ``C + n`` (with
``growCost`` terms for memory instructions) and get a packed sibling ``∃ C', RD …``.  Blocks with a
warm/cold instruction (SLOAD, SSTORE, BALANCE, EXTCODEHASH, EXTCODESIZE) conclude
``∃ C', C ≤ C' ∧ RD …``, as their steppers do.  Semantic side conditions become hypotheses of the
summary: the stack bound ``R.length + n ≤ 1024``, the JUMPI condition (``b ≠ 0`` / ``b = 0``),
``msg.isStatic = false`` for state changes and logs, a jump destination taken from the stack, and
the memory facts below.  Unsupported instructions become explicit boundaries, with independently
quantified summaries for every maximal supported segment on either side.

Memory: MSTORE makes ``writeWord mem a v``.  MLOAD, KECCAK256 and RETURN read memory through
EthLib's ``Holds``: the summary quantifies the value read (``m<pc> : U256``, ``kb<pc>``/``out :
ByteArray``) and takes ``Holds mem a (wordBytes m<pc>)`` (and the sizes) as hypotheses, so it
composes with any memory the caller can describe.  MSTORE8 and the copies keep the exact memory
``memoryWrite (grow mem …) …`` of their steppers.

Example:
  scripts/generate_rd_blocks.py contract.hex --name runtime \
    --code-term My.bytecode --bytecode-import My.Bytecode --disassembly My.Bytecode \
    --output RuntimeBlocks.lean
  This also writes a compact theorem index to RuntimeBlocks.index by default.

With ``--disassembly <M>.Bytecode`` (the contract's bytecode file, see ``gen_bytecode.py``) the
decode facts of a block come from the disassembly (``decodes_code hF``) and a jump to a literal
``JUMPDEST`` is proved by ``jumpdest_code``.  Without it (plain runtime code only) each decode is
evaluated in the kernel at the minimum fork and lifted (``op_at hF``), and jumps use ``jump_dest``.

For creation bytecode, ``--creation-code`` treats ``--code-term`` as the fixed compiler-produced
prefix: every summary quantifies an arbitrary ``tail`` and runs over ``codeTerm ++ tail``.
For runtime immutables, ``--layout-term MyContract.immutableLayout`` (with ``--import`` of the
layout's module) runs over ``layout.runtime codeTerm immWords``, whose 32-byte sites push
``immWords "key"``.  ``--runtime-suffix`` quantifies arbitrary bytes appended to the template, as
in Vyper's immutable scheme (``template ++ suffix``).  These three modes need ``--disassembly``.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import tempfile
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Iterable

from bytecode_io import parse_bytecode_text, read_bytecode, read_bytecode_file


ROOT = Path(__file__).resolve().parent.parent
TERMINATORS = {0x00, 0x56, 0x57, 0xF3, 0xFD, 0xFE, 0xFF}
MAX_SUMMARY_INSTRUCTIONS = 64

# EthLib's `Fork`, in order (`EthLib/Base/Fork.lean`); `≤` compares positions.
FORKS = ["frontier", "homestead", "daoFork", "tangerineWhistle", "spuriousDragon", "byzantium",
         "constantinople", "petersburg", "istanbul", "muirGlacier", "phase0", "berlin", "london",
         "altair", "arrowGlacier", "grayGlacier", "bellatrix", "paris", "shapella", "dencun",
         "pectra", "fusaka", "bpo1", "bpo2", "bpo3", "bpo4", "bpo5", "glamsterdam", "hegota"]
DEFAULT_MIN_FORK = "dencun"



# Closes a counter equation. A stepper may leave a literal as `(n : U256).toNat` where the
# statement has `n` (e.g. CODECOPY's source offset inside a memory term), which `omega` sees as
# different atoms; reducing those literals first makes them agree.
COUNTER_TACTIC = "(by rd_counters)"
COUNTER_MACRO = ("local macro \"rd_counters\" : tactic => `(tactic| first | omega | "
                 "(simp only [BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, Nat.reduceMod, Nat.reducePow]; omega))")

def fork_index(name: str) -> int:
    try:
        return FORKS.index(name)
    except ValueError as error:
        raise ValueError(f"unknown fork {name!r}; expected one of {', '.join(FORKS)}") from error


def op_since(byte: int) -> str:
    """The fork that adds the opcode of ``byte`` (EthLib's `Op.since`); a byte that is no opcode
    is `frontier`, as `Instr.since` has it."""
    if byte == 0xF4:
        return "homestead"
    if byte in (0x3D, 0x3E, 0xFA, 0xFD):
        return "byzantium"
    if byte in (0x1B, 0x1C, 0x1D, 0x3F, 0xF5):
        return "constantinople"
    if byte in (0x46, 0x47):
        return "istanbul"
    if byte == 0x48:
        return "london"
    if byte == 0x5F:
        return "shapella"
    if byte in (0x49, 0x4A, 0x5C, 0x5D, 0x5E):
        return "dencun"
    if byte == 0x1E:
        return "fusaka"
    if byte in (0x4B, 0xE6, 0xE7, 0xE8):
        return "glamsterdam"
    return "frontier"


@dataclass(frozen=True)
class Instruction:
    pc: int
    opcode: int
    name: str
    width: int = 0
    argument: int | None = None
    complete: bool = True

    @property
    def size(self) -> int:
        return self.width + 1


def push_const_zero(ins: Instruction) -> bool:
    return 0x60 <= ins.opcode <= 0x7F and ins.argument == 0


def zero_push(ins: Instruction) -> bool:
    return ins.opcode == 0x5F or push_const_zero(ins)


def match_return_data_copy_full(
    run: list[Instruction], start: int,
) -> bool:
    """Recognize `RETURNDATACOPY(0, 0, RETURNDATASIZE)`, which segments do not split."""
    if start < 0 or start + 4 > len(run):
        return False
    first, second, third, fourth = run[start:start + 4]
    return (first.opcode == 0x3D and fourth.opcode == 0x3E
            and zero_push(second) and (zero_push(third) or third.opcode == 0x80))


NAMES = {
    0x00: "stop", 0x01: "add", 0x02: "mul", 0x03: "sub", 0x04: "div", 0x05: "sdiv",
    0x06: "mod", 0x07: "smod", 0x08: "addmod", 0x09: "mulmod", 0x0A: "exp", 0x0B: "signextend",
    0x10: "lt", 0x11: "gt", 0x12: "slt", 0x13: "sgt", 0x14: "eq", 0x15: "iszero", 0x16: "and",
    0x17: "or", 0x18: "xor", 0x19: "not", 0x1A: "byte", 0x1B: "shl", 0x1C: "shr", 0x1D: "sar",
    0x1E: "clz", 0x20: "keccak256",
    0x30: "address", 0x31: "balance", 0x32: "origin", 0x33: "caller", 0x34: "callvalue",
    0x35: "calldataload", 0x36: "calldatasize", 0x37: "calldatacopy", 0x38: "codesize",
    0x39: "codecopy", 0x3A: "gasprice", 0x3B: "extcodesize", 0x3C: "extcodecopy",
    0x3D: "returndatasize", 0x3E: "returndatacopy", 0x3F: "extcodehash",
    0x40: "blockhash", 0x41: "coinbase", 0x42: "timestamp", 0x43: "number", 0x44: "prevrandao",
    0x45: "gaslimit", 0x46: "chainid", 0x47: "selfbalance", 0x48: "basefee", 0x49: "blobhash",
    0x4A: "blobbasefee",
    0x50: "pop", 0x51: "mload", 0x52: "mstore", 0x53: "mstore8", 0x54: "sload", 0x55: "sstore",
    0x56: "jump", 0x57: "jumpi", 0x58: "pc", 0x59: "msize", 0x5A: "gas", 0x5B: "jumpdest",
    0x5C: "tload", 0x5D: "tstore", 0x5E: "mcopy", 0x5F: "push0",
    0xA0: "log0", 0xA1: "log1", 0xA2: "log2", 0xA3: "log3", 0xA4: "log4",
    0xF0: "create", 0xF1: "call", 0xF2: "callcode", 0xF3: "return", 0xF4: "delegatecall",
    0xF5: "create2", 0xFA: "staticcall", 0xFD: "revert", 0xFE: "invalid", 0xFF: "selfdestruct",
}


def opcode_name(op: int) -> str:
    if 0x60 <= op <= 0x7F:
        return f"push{op - 0x5F}"
    if 0x80 <= op <= 0x8F:
        return f"dup{op - 0x7F}"
    if 0x90 <= op <= 0x9F:
        return f"swap{op - 0x8F}"
    return NAMES.get(op, f"unsupported_{op:02x}")


def validate_immutable_sites(raw: object, code: bytes) -> dict[int, tuple[int, str]]:
    """Validate complete PUSH20/PUSH32 payload sites and return widths and keys."""
    if not isinstance(raw, list):
        raise ValueError("Lean immutable layout must contain a sites list")
    starts = {ins.pc + 1: ins.width for ins in disassemble(code)
              if ins.opcode in (0x73, 0x7F) and ins.complete}
    sites: dict[int, tuple[int, str]] = {}
    for entry in raw:
        if not isinstance(entry, dict):
            raise ValueError("each immutable site must be an object")
        off, length, key = entry.get("offset"), entry.get("length"), entry.get("key")
        if type(off) is not int or not isinstance(key, str) or not key:
            raise ValueError("immutable sites require an integer offset and nonempty key")
        if type(length) is not int or length not in (20, 32):
            raise ValueError(f"immutable site {off} must have length 20 or 32")
        if off in sites or starts.get(off) != length:
            raise ValueError(f"immutable site {off} is repeated or is not a PUSH{length} payload")
        if any(not (off + length <= previous or previous + prev_width <= off)
               for previous, (prev_width, _) in sites.items()):
            raise ValueError(f"immutable site {off} overlaps another site")
        sites[off] = (length, key)
    return sites


def read_lean_layout(layout_term: str, imports: list[str], code: bytes) -> dict[int, tuple[int, str]]:
    """Evaluate one imported Lean Layout, then validate its sites against bytecode."""
    source = ["import Reasoning.Immutables", *(f"import {module}" for module in imports),
              "open Lean Reasoning.Immutables",
              "#eval show IO Unit from do",
              f"  let sites := ({layout_term} : Layout).sites.map fun (off, width, key) =>",
              '    Json.mkObj [("offset", toJson off), ("length", toJson width), ("key", toJson key)]',
              '  IO.println ("IMMUTABLE_LAYOUT_JSON=" ++ (toJson sites).compress)', ""]
    with tempfile.TemporaryDirectory(prefix="equivm-layout-") as directory:
        probe = Path(directory) / "ReadImmutableLayout.lean"
        probe.write_text("\n".join(source), encoding="utf-8")
        try:
            result = subprocess.run(
                ["lake", "env", "lean", str(probe)],
                cwd=Path(__file__).resolve().parent.parent,
                text=True, capture_output=True, check=False, timeout=120,
            )
        except (OSError, subprocess.TimeoutExpired) as error:
            raise ValueError(f"could not evaluate Lean immutable layout: {error}") from error
    if result.returncode != 0:
        raise ValueError(f"could not evaluate Lean immutable layout:\n{result.stderr or result.stdout}")
    prefix = "IMMUTABLE_LAYOUT_JSON="
    lines = [line[len(prefix):] for line in result.stdout.splitlines()
             if line.startswith(prefix)]
    if len(lines) != 1:
        raise ValueError("Lean immutable layout evaluation produced no unique sites list")
    try:
        return validate_immutable_sites(json.loads(lines[0]), code)
    except json.JSONDecodeError as error:
        raise ValueError("Lean immutable layout evaluation produced invalid JSON") from error


def disassemble(code: bytes) -> list[Instruction]:
    out: list[Instruction] = []
    pc = 0
    while pc < len(code):
        op = code[pc]
        width = op - 0x5F if 0x60 <= op <= 0x7F else 0
        data = code[pc + 1:pc + 1 + width]
        complete = len(data) == width
        if not complete:
            data = data + bytes(width - len(data))
        out.append(Instruction(pc, op, opcode_name(op), width,
                               int.from_bytes(data, "big") if width else None, complete))
        pc += 1 + width
    return out


def blocks(instructions: list[Instruction]) -> list[list[Instruction]]:
    if not instructions:
        return []
    starts = {instructions[0].pc}
    for i, ins in enumerate(instructions):
        if ins.opcode == 0x5B:
            starts.add(ins.pc)
        if ins.opcode in TERMINATORS and i + 1 < len(instructions):
            starts.add(instructions[i + 1].pc)
    result: list[list[Instruction]] = []
    current: list[Instruction] = []
    for ins in instructions:
        if current and ins.pc in starts:
            result.append(current)
            current = []
        current.append(ins)
        if ins.opcode in TERMINATORS:
            result.append(current)
            current = []
    if current:
        result.append(current)
    return result


def strip_solidity_metadata(code: bytes) -> bytes:
    """Remove a standard length-suffixed solc CBOR metadata map for block discovery.

    The full byte array is still emitted/referenced in theorem statements and decode proofs.
    """
    if len(code) < 3:
        return code
    metadata_length = int.from_bytes(code[-2:], "big")
    start = len(code) - metadata_length - 2
    if start < 0 or start >= len(code) - 2:
        return code
    # CBOR major type 5 (map), including the indefinite-length map marker.
    if code[start] & 0xE0 != 0xA0:
        return code
    return code[:start]


def lean_ident(value: str) -> str:
    ident = re.sub(r"[^A-Za-z0-9_]", "_", value)
    if not ident or ident[0].isdigit():
        ident = "rd_" + ident
    return ident


def word_lit(value: int) -> str:
    """A `U256` numeral."""
    return f"({value} : U256)" if value < 1 << 32 else f"(0x{value:x} : U256)"


def u256_nat(value: int) -> str:
    """Kept for callers of the old API: a `U256` numeral."""
    return word_lit(value)


WORD_LIT = re.compile(r"\((\d+|0x[0-9a-f]+) : U256\)")


def static_word_value(term: str) -> int | None:
    match = WORD_LIT.fullmatch(term)
    return int(match.group(1), 0) if match else None


def is_static_word(term: str) -> bool:
    return static_word_value(term) is not None


def to_nat(term: str) -> str:
    """`term.toNat`, as a Nat numeral when the word is a numeral."""
    value = static_word_value(term)
    return str(value) if value is not None else f"{term}.toNat"


def stack_term(values: list[str]) -> str:
    return "R" if not values else "(" + " :: ".join(values + ["R"]) + ")"


@dataclass(frozen=True)
class LeanParam:
    name: str
    typ: str


def term_mentions_name(term: str, name: str) -> bool:
    return re.search(rf"(?<![\w'.]){re.escape(name)}(?![\w'])", term) is not None


def summary_params(summary: Summary, creation_code: bool, immutable_code: bool = False,
                   runtime_suffix: bool = False) -> list[LeanParam]:
    """The implicit parameters of a summary, in order (`fork` is a section variable)."""
    specs: list[LeanParam] = []
    if creation_code:
        specs.append(LeanParam("tail", "ByteArray"))
    if immutable_code:
        specs.append(LeanParam("immWords", "String → U256"))
    if runtime_suffix:
        specs.append(LeanParam("suffix", "ByteArray"))
    specs.extend([
        LeanParam("msg", "Message fork"),
        LeanParam("g", "Nat"),
        LeanParam("e0", "Evm fork Nat"),
        LeanParam("mem", "ByteArray"),
        LeanParam("rdata", "ByteArray"),
        LeanParam("st", "TransactionState"),
        LeanParam("C", "Nat"),
    ])
    specs.extend(LeanParam(name, "U256") for name in summary.stack_in)
    specs.append(LeanParam("R", "List U256"))
    specs.extend(LeanParam(name, typ) for name, typ in summary.extra_vars)
    return specs


def render_binders(specs: list[LeanParam]) -> str:
    """Implicit binders, grouping neighbours of the same type."""
    groups: list[tuple[list[str], str]] = []
    for spec in specs:
        if groups and groups[-1][1] == spec.typ:
            groups[-1][0].append(spec.name)
        else:
            groups.append(([spec.name], spec.typ))
    return " ".join(f"{{{' '.join(names)} : {typ}}}" for names, typ in groups)


def final_value_deps(term: str, specs: list[LeanParam],
                     code_dep_names: tuple[str, ...] = ()) -> list[LeanParam]:
    return [spec for spec in specs
            if term_mentions_name(term, spec.name)
            or ("__CODE__" in term and spec.name in code_dep_names)]


def render_def_params(deps: list[LeanParam]) -> str:
    return "".join(f" {{{dep.name} : {dep.typ}}}" for dep in deps)


def render_def_app(name: str, deps: list[LeanParam]) -> str:
    if not deps:
        return name
    args = " ".join(f"({dep.name} := {dep.name})" for dep in deps)
    return f"({name} {args})"


@dataclass(frozen=True)
class FinalValueDefs:
    lines: list[str]
    stack: str
    memory: str


def render_final_value_defs(base_name: str, summary: Summary, effective_code_term: str,
                            creation_code: bool, immutable_code: bool = False,
                            runtime_suffix: bool = False) -> FinalValueDefs:
    """The final stack and memory of a summary as definitions, when they differ from the
    input ones, so that statements stay short."""
    specs = summary_params(summary, creation_code, immutable_code, runtime_suffix)
    specs.insert(0, LeanParam("hF", f"Fork.{summary.min_fork} ≤ fork"))
    specs.extend(LeanParam(name, "U256") for name in summary.existential_words)
    stack_name = f"{base_name}_stack"
    memory_name = f"{base_name}_memory"
    raw_input_stack_body = stack_term(summary.stack_in)
    raw_stack_body = stack_term(summary.stack_out)
    raw_memory_body = summary.mem
    stack_body = raw_stack_body.replace("__CODE__", effective_code_term)
    memory_body = raw_memory_body.replace("__CODE__", effective_code_term)
    code_dep_names = (("tail",) if creation_code else
                      ("suffix",) if runtime_suffix else
                      ("immWords",) if immutable_code else ())
    stack_deps = final_value_deps(raw_stack_body, specs, code_dep_names)
    memory_deps = final_value_deps(raw_memory_body, specs, code_dep_names)

    lines: list[str] = []
    stack_ref = stack_body
    memory_ref = memory_body
    if raw_stack_body != raw_input_stack_body:
        lines.extend([
            f"/-- Final stack for bytecode block summary `{base_name}`. -/",
            f"abbrev {stack_name}{render_def_params(stack_deps)} : List U256 :=",
            f"  {stack_body}",
        ])
        stack_ref = render_def_app(stack_name, stack_deps)
    if raw_memory_body != "mem":
        if lines:
            lines.append("")
        lines.extend([
            f"/-- Final memory for bytecode block summary `{base_name}`. -/",
            f"abbrev {memory_name}{render_def_params(memory_deps)} : ByteArray :=",
            f"  {memory_body}",
        ])
        memory_ref = render_def_app(memory_name, memory_deps)
    return FinalValueDefs(lines, stack_ref, memory_ref)


def summary_name(prefix: str, block: list[Instruction], branch: str | None) -> str:
    suffix = ""
    if branch == "taken":
        suffix = "_taken"
    elif branch == "fallthrough":
        suffix = "_fallthrough"
    return f"{prefix}_block_{block[0].pc}{suffix}"


@dataclass(frozen=True)
class GeneratedUnit:
    text: str
    theorem_names: tuple[str, ...] = ()
    pcs: tuple[int, ...] = ()


@dataclass(frozen=True)
class IndexEntry:
    theorem: str
    file: str
    start_line: int
    end_line: int
    pcs: tuple[int, ...]


Unit = str | GeneratedUnit


def unit_text(unit: Unit) -> str:
    return unit.text if isinstance(unit, GeneratedUnit) else unit


# Instructions that push a frame read: (stepper, pushed term, price).
READS = {
    0x30: ("address", "msg.currentTarget.toU256", 2),
    0x32: ("origin", "msg.txEnv.origin.toU256", 2),
    0x33: ("caller", "msg.caller.toU256", 2),
    0x34: ("callvalue", "msg.value", 2),
    0x36: ("calldatasize", "(BitVec.ofNat 256 msg.data.size)", 2),
    0x38: ("codesize", "(BitVec.ofNat 256 __CODE__.size)", 2),
    0x3D: ("returndatasize", "(BitVec.ofNat 256 rdata.size)", 2),
    0x41: ("coinbase", "msg.blockEnv.coinbase.toU256", 2),
    0x42: ("timestamp", "msg.blockEnv.timestamp", 2),
    0x43: ("number", "(BitVec.ofNat 256 msg.blockEnv.number)", 2),
    0x45: ("gaslimit", "(BitVec.ofNat 256 msg.blockEnv.gasLimit)", 2),
    0x46: ("chainid", "(BitVec.ofNat 256 msg.blockEnv.chainId.toNat)", 2),
}

# Two-operand instructions: (pushed term from the top `a` and the next `b`, price).
BINOPS = {
    0x01: (lambda a, b: f"({a} + {b})", 3),
    0x02: (lambda a, b: f"({a} * {b})", 5),
    0x03: (lambda a, b: f"({a} - {b})", 3),
    0x04: (lambda a, b: f"(div {a} {b})", 5),
    0x05: (lambda a, b: f"(sdiv {a} {b})", 5),
    0x06: (lambda a, b: f"(mod {a} {b})", 5),
    0x07: (lambda a, b: f"(smod {a} {b})", 5),
    0x0B: (lambda a, b: f"(signextend {a} {b})", 5),
    0x10: (lambda a, b: f"(lessThan {a} {b})", 3),
    0x11: (lambda a, b: f"(greaterThan {a} {b})", 3),
    0x12: (lambda a, b: f"(signedLessThan {a} {b})", 3),
    0x13: (lambda a, b: f"(signedGreaterThan {a} {b})", 3),
    0x14: (lambda a, b: f"(equal {a} {b})", 3),
    0x16: (lambda a, b: f"(bitwiseAnd {a} {b})", 3),
    0x17: (lambda a, b: f"(bitwiseOr {a} {b})", 3),
    0x18: (lambda a, b: f"(bitwiseXor {a} {b})", 3),
    0x1A: (lambda a, b: f"(getByte {a} {b})", 3),
    0x1B: (lambda a, b: f"(bitwiseShl {a} {b})", 3),
    0x1C: (lambda a, b: f"(bitwiseShr {a} {b})", 3),
    0x1D: (lambda a, b: f"(bitwiseSar {a} {b})", 3),
}

UNOPS = {
    0x15: ("isZero", 3),
    0x19: ("bitwiseNot", 3),
    0x1E: ("countLeadingZeros", 5),
}

# Instructions whose stepper needs a fork bound beyond its own decode: (stepper, fork).
FORK_ARGS = {0x0A: "spuriousDragon", 0x44: "paris", 0x48: "london"}


# (minimum stack depth before the opcode, pop count, push count)
def stack_shape(ins: Instruction) -> tuple[int, int, int]:
    """The stack shape of an instruction with an RD stepper, or `ValueError`."""
    op = ins.opcode
    if op in {0x00, 0x5B, 0xFE}:
        return (0, 0, 0)
    if op == 0x5F or 0x60 <= op <= 0x7F or op in READS or op in {0x44, 0x47, 0x48, 0x59, 0x5A}:
        return (0, 0, 1)
    if 0x80 <= op <= 0x8F:
        return (op - 0x7F, 0, 1)
    if 0x90 <= op <= 0x9F:
        return (op - 0x8F + 1, 0, 0)
    if op in UNOPS or op in {0x31, 0x35, 0x3B, 0x3F, 0x40, 0x51, 0x54, 0x5C}:
        return (1, 1, 1)
    if op in {0x50, 0x56}:
        return (1, 1, 0)
    if op in BINOPS or op in {0x0A, 0x20}:
        return (2, 2, 1)
    if op in {0x08, 0x09}:
        return (3, 3, 1)
    if op in {0x52, 0x53, 0x55, 0x57, 0x5D, 0xA0, 0xF3, 0xFD}:
        return (2, 2, 0)
    if op in {0x37, 0x39, 0x3E, 0x5E}:
        return (3, 3, 0)
    if 0xA1 <= op <= 0xA4:
        n = op - 0xA0 + 2
        return (n, n, 0)
    raise ValueError(f"no RD stepper for opcode 0x{op:02x} ({ins.name}) at pc {ins.pc}")


def required_input_depth(block: list[Instruction]) -> int:
    height = 0
    required = 0
    for ins in block:
        need, pops, pushes = stack_shape(ins)
        required = max(required, need - height)
        height += pushes - pops
    return required


def instruction_is_supported(ins: Instruction, min_fork: str = DEFAULT_MIN_FORK) -> bool:
    """Whether ``simulate`` has an RD stepper for this instruction, and the instruction exists at
    ``min_fork`` (a summary holds at every fork from ``min_fork`` on)."""
    if not ins.complete:
        return False
    if fork_index(op_since(ins.opcode)) > fork_index(min_fork):
        return False
    try:
        stack_shape(ins)
        return True
    except ValueError:
        return False


def supported_segments(block: list[Instruction], min_fork: str = DEFAULT_MIN_FORK,
                       ) -> list[list[Instruction] | Instruction]:
    """Split a basic block into supported runs and unsupported singleton boundaries."""
    result: list[list[Instruction] | Instruction] = []
    current: list[Instruction] = []
    for ins in block:
        if instruction_is_supported(ins, min_fork):
            current.append(ins)
        else:
            if current:
                result.append(current)
                current = []
            result.append(ins)
    if current:
        result.append(current)
    return result


def bounded_supported_segments(
    block: list[Instruction], max_instructions: int = MAX_SUMMARY_INSTRUCTIONS,
    min_fork: str = DEFAULT_MIN_FORK,
) -> list[list[Instruction] | Instruction]:
    """Split supported runs without cutting through a full return-data copy."""
    if max_instructions <= 0:
        raise ValueError("max summary instruction count must be positive")
    result: list[list[Instruction] | Instruction] = []
    for piece in supported_segments(block, min_fork):
        if isinstance(piece, Instruction):
            result.append(piece)
            continue
        start = 0
        while start < len(piece):
            end = min(start + max_instructions, len(piece))
            if end < len(piece):
                crossing = [i for i in range(start, end)
                            if match_return_data_copy_full(piece, i)
                            and i + 4 > end]
                if crossing:
                    end = min(crossing)
            if end == start:
                end = start + 4 if match_return_data_copy_full(piece, start) else start + max_instructions
            result.append(piece[start:end])
            start = end
    return result


def block_cost(costs: Iterable[str | int]) -> str:
    """The sum of the prices, numerals first: `n + t₁ + …`."""
    numeric = 0
    symbolic: list[str] = []
    for cost in costs:
        if isinstance(cost, int):
            numeric += cost
        else:
            symbolic.append(cost)
    terms = ([str(numeric)] if numeric or not symbolic else []) + symbolic
    return " + ".join(terms)


@dataclass(frozen=True)
class Step:
    """One line of the rule chain.

    The line has placeholders: ``__DEC__`` for the `opAt` fact of the instruction, ``__ARG__`` for
    the `pushData` fact of a push, ``__VALID__`` for the proof that a jump target is valid,
    ``__INVLT__``/``__INVB__`` for the facts of an `INVALID` byte, ``__CODE__`` for the code.
    ``valid`` is what replaces ``__VALID__`` without a disassembly fact: a hypothesis or
    `(by jump_dest)`.
    """
    line: str
    rule: str
    valid: str | None = None


@dataclass
class Summary:
    stack_in: list[str]
    stack_out: list[str]
    mem: str
    state: str
    pc: str
    costs: list[str | int]
    steps: list[Step]
    existential_counters: bool
    terminal: str | None
    extra_hypotheses: list[tuple[str, str]]
    extra_vars: list[tuple[str, str]]
    branch: str | None
    max_stack_prefix: int
    existential_words: list[str]
    last_cursor: str
    # the jump target, if it is a literal
    jump_target: int | None
    min_fork: str = DEFAULT_MIN_FORK

    @property
    def proof(self) -> list[str]:
        return [step.line for step in self.steps]


def simulate(block: list[Instruction], branch: str | None,
             decode_proof: str | None = None,
             creation_prefix: str | None = None,
             immutable_sites: dict[int, tuple[int, str]] | None = None,
             runtime_suffix: bool = False,
             min_fork: str = DEFAULT_MIN_FORK) -> Summary:
    """Run a block symbolically.  ``decode_proof``, ``creation_prefix`` and ``runtime_suffix``
    are kept for the callers of the old interface; the decode facts are filled in by
    `chain_lines`."""
    del decode_proof, creation_prefix, runtime_suffix
    depth = required_input_depth(block)
    initial = [f"x{i}" for i in range(depth)]
    stack = initial.copy()
    mem = "mem"
    state = "st"
    pc = str(block[0].pc)
    costs: list[str | int] = []
    steps: list[Step] = []
    existential = False
    terminal: str | None = None
    extra_hypotheses: list[tuple[str, str]] = []
    extra_vars: list[tuple[str, str]] = []
    rno = 0
    cno = 0
    max_stack_prefix = len(stack)
    existential_words: list[str] = []
    jump_target: int | None = None

    def require(name: str, proposition: str) -> str:
        """Add a side condition to the block theorem.  A repeated name (``hstatic``, a fork
        bound) is shared by every instruction that needs it."""
        existing = next((term for hyp, term in extra_hypotheses if hyp == name), None)
        if existing is not None:
            if existing != proposition:
                raise ValueError(f"conflicting block hypothesis {name}")
            return name
        extra_hypotheses.append((name, proposition))
        return name

    def fresh(name: str, typ: str) -> str:
        extra_vars.append((name, typ))
        return name

    def fork_proof(fork: str) -> str:
        """A proof of `Fork.<fork> ≤ fork`: from `hF` when the minimum fork is later, else a
        hypothesis."""
        if fork_index(fork) <= fork_index(min_fork):
            return "(Nat.le_trans (by decide) hF)"
        return require(f"hfork_{fork}", f"Fork.{fork} ≤ fork")

    def emit(line: str, rule: str, valid: str | None = None) -> None:
        steps.append(Step(line, rule, valid))

    def next_r() -> tuple[str, str]:
        nonlocal rno
        before = f"r{rno}"
        rno += 1
        return before, f"r{rno}"

    def obtain(after: str, call: str, rule: str) -> None:
        """A warm/cold stepper: its counter is existential."""
        nonlocal existential, cno
        cno += 1
        existential = True
        emit(f"  obtain ⟨C{cno}, hC{cno}, {after}⟩ := {call}", rule)

    def valid_jump(dest: str) -> str:
        """What proves a jump target valid without the disassembly: `jump_dest` for a literal,
        a hypothesis for a word from the stack."""
        nonlocal jump_target
        jump_target = static_word_value(dest)
        if jump_target is not None:
            return "(by jump_dest)"
        return require("hvalid", f"isValidJumpDest (validJumpDestinations __CODE__) "
                                 f"{to_nat(dest)} = true")

    statics = "hstatic"
    for index, ins in enumerate(block):
        op = ins.opcode
        before, after = next_r()
        dec = "__DEC__"
        ov = "(by rd_ov)"

        if op == 0x5F:
            stack.insert(0, "(0 : U256)")
            emit(f"  have {after} := {before}.push0 {dec} {ov}", "push0")
            costs.append(2)
        elif 0x60 <= op <= 0x7F:
            assert ins.argument is not None
            value = (f"(immWords {json.dumps(immutable_sites[ins.pc + 1][1])})"
                     if immutable_sites is not None and ins.pc + 1 in immutable_sites
                     else word_lit(ins.argument))
            stack.insert(0, value)
            emit(f"  have {after} := {before}.push{ins.width} {value} {dec} __ARG__ {ov}",
                 f"push{ins.width}")
            costs.append(3)
        elif 0x80 <= op <= 0x8F:
            n = op - 0x7F
            stack.insert(0, stack[n - 1])
            emit(f"  have {after} := {before}.dup{n} {dec} {ov}", f"dup{n}")
            costs.append(3)
        elif 0x90 <= op <= 0x9F:
            n = op - 0x8F
            stack[0], stack[n] = stack[n], stack[0]
            emit(f"  have {after} := {before}.swap{n} {dec}", f"swap{n}")
            costs.append(3)
        elif op in BINOPS:
            fn, price = BINOPS[op]
            a, b = stack.pop(0), stack.pop(0)
            stack.insert(0, fn(a, b))
            emit(f"  have {after} := {before}.{ins.name} {dec}", ins.name)
            costs.append(price)
        elif op == 0x0A:
            a, b = stack.pop(0), stack.pop(0)
            stack.insert(0, f"(exp {a} {b})")
            emit(f"  have {after} := {before}.exp {fork_proof('spuriousDragon')} {dec}", "exp")
            costs += [10, f"50 * exponentBytes {b}"]
        elif op in UNOPS:
            fn, price = UNOPS[op]
            a = stack.pop(0)
            stack.insert(0, f"({fn} {a})")
            emit(f"  have {after} := {before}.{ins.name} {dec}", ins.name)
            costs.append(price)
        elif op in {0x08, 0x09}:
            a, b, c = stack.pop(0), stack.pop(0), stack.pop(0)
            stack.insert(0, f"({ins.name} {a} {b} {c})")
            emit(f"  have {after} := {before}.{ins.name} {dec}", ins.name)
            costs.append(8)
        elif op == 0x50:
            stack.pop(0)
            emit(f"  have {after} := {before}.pop {dec}", "pop")
            costs.append(2)
        elif op in READS:
            rule, pushed, price = READS[op]
            stack.insert(0, pushed)
            emit(f"  have {after} := {before}.{rule} {dec} {ov}", rule)
            costs.append(price)
        elif op == 0x59:
            stack.insert(0, f"(BitVec.ofNat 256 {mem}.size)")
            emit(f"  have {after} := {before}.msize {dec} {ov}", "msize")
            costs.append(2)
        elif op == 0x47:
            stack.insert(0, f"({state}.getAccount msg.currentTarget).balance")
            emit(f"  have {after} := {before}.selfbalance {dec} {ov}", "selfbalance")
            costs.append(5)
        elif op == 0x44:
            hfork = fork_proof("paris")
            stack.insert(0, f"(U256.fromBeBytes (msg.blockEnv.prevRandao {hfork}))")
            emit(f"  have {after} := {before}.prevrandao {hfork} {dec} {ov}", "prevrandao")
            costs.append(2)
        elif op == 0x48:
            hfork = fork_proof("london")
            stack.insert(0, f"(BitVec.ofNat 256 (msg.blockEnv.baseFeePerGas {hfork}))")
            emit(f"  have {after} := {before}.basefee {hfork} {dec} {ov}", "basefee")
            costs.append(2)
        elif op == 0x35:
            a = stack.pop(0)
            stack.insert(0, f"(loadWord msg.data {to_nat(a)} 32)")
            emit(f"  have {after} := {before}.calldataload {dec}", "calldataload")
            costs.append(3)
        elif op == 0x51:
            # MLOAD of a word that memory holds, named by the summary
            a = stack.pop(0)
            value = fresh(f"m{ins.pc}", "U256")
            hold = require(f"hm{ins.pc}", f"Holds {mem} {to_nat(a)} (wordBytes {value})")
            stack.insert(0, value)
            emit(f"  have {after} := {before}.mloadHolds {dec} {hold}", "mloadHolds")
            costs.append(3)
        elif op == 0x52:
            a, b = stack.pop(0), stack.pop(0)
            costs += [3, f"growCost {mem} [({a}, 32)]"]
            mem = f"(writeWord {mem} {a} {b})"
            emit(f"  have {after} := {before}.mstoreW {dec}", "mstoreW")
        elif op == 0x53:
            a, b = stack.pop(0), stack.pop(0)
            costs += [3, f"growCost {mem} [({a}, 1)]"]
            mem = (f"(memoryWrite (grow {mem} [({a}, 1)]) {to_nat(a)} "
                   f"⟨#[UInt8.ofNat {to_nat(b)}]⟩)")
            emit(f"  have {after} := RD.genMstore8 {before} {dec}", "genMstore8")
        elif op == 0x20:
            # KECCAK256 of bytes that memory holds, named by the summary
            a, b = stack.pop(0), stack.pop(0)
            data = fresh(f"kb{ins.pc}", "ByteArray")
            hold = require(f"hk{ins.pc}", f"Holds {mem} {to_nat(a)} {data}")
            size = require(f"hks{ins.pc}", f"{data}.size = {to_nat(b)}")
            stack.insert(0, f"(keccak {data})")
            emit(f"  have {after} := {before}.keccakHolds {dec} {hold} {size} rfl", "keccakHolds")
            costs.append(f"keccak256Cost {b}")
        elif op in {0x37, 0x39, 0x3E}:
            a, b, c = stack.pop(0), stack.pop(0), stack.pop(0)
            grown = f"(grow {mem} [({a}, {c})])"
            if op == 0x37:
                data = f"⟨(bufferRead msg.data {to_nat(b)} {to_nat(c)}).toArray⟩"
                rule, extra = "genCalldatacopy", ""
            elif op == 0x39:
                data = f"⟨(bufferRead __CODE__ {to_nat(b)} {to_nat(c)}).toArray⟩"
                rule, extra = "genCodecopy", ""
            else:
                data = f"(memoryReadBytes rdata {to_nat(b)} {to_nat(c)})"
                guard = require(f"hguard{ins.pc}", f"{to_nat(b)} + {to_nat(c)} ≤ rdata.size")
                rule, extra = "genReturndatacopy", f" {guard}"
            costs += [3, f"3 * wordCount {c}.toNat", f"growCost {mem} [({a}, {c})]"]
            mem = f"(memoryWrite {grown} {to_nat(a)} {data})"
            emit(f"  have {after} := RD.{rule} {before} {dec}{extra}", rule)
        elif op == 0x5E:
            a, b, c = stack.pop(0), stack.pop(0), stack.pop(0)
            ranges = f"[({b}, {c}), ({a}, {c})]"
            costs += [3, f"3 * wordCount {c}.toNat", f"growCost {mem} {ranges}"]
            mem = (f"(memoryWrite (grow {mem} {ranges}) {to_nat(a)} "
                   f"(memoryReadBytes (grow {mem} {ranges}) {to_nat(b)} {to_nat(c)}))")
            emit(f"  have {after} := RD.genMcopy {before} {dec}", "genMcopy")
        elif op == 0x54:
            a = stack.pop(0)
            stack.insert(0, f"({state}.getStorage msg.currentTarget (U256.toBeBytes {a}))")
            obtain(after, f"{before}.sload {dec} {ov}", "sload")
        elif op == 0x55:
            a, v = stack.pop(0), stack.pop(0)
            hs = require(statics, "msg.isStatic = false")
            obtain(after, f"{before}.sstore {dec} {hs}", "sstore")
            state = f"(sstoreState {state} msg.currentTarget (U256.toBeBytes {a}) {v})"
        elif op == 0x5C:
            a = stack.pop(0)
            stack.insert(0, f"({state}.getTransientStorage msg.currentTarget (U256.toBeBytes {a}))")
            emit(f"  have {after} := {before}.tload {dec}", "tload")
            costs.append(100)
        elif op == 0x5D:
            a, v = stack.pop(0), stack.pop(0)
            hs = require(statics, "msg.isStatic = false")
            emit(f"  have {after} := {before}.tstore {dec} {hs}", "tstore")
            state = f"({state}.setTransientStorage msg.currentTarget (U256.toBeBytes {a}) {v})"
            costs.append(100)
        elif op == 0x31:
            a = stack.pop(0)
            stack.insert(0, f"({state}.getAccount (toAddressMasked {a})).balance")
            obtain(after, f"{before}.balance {dec}", "balance")
        elif op == 0x3F:
            a = stack.pop(0)
            stack.insert(0, f"(codeHashWord ({state}.getAccount (toAddressMasked {a})))")
            obtain(after, f"{before}.extcodehash {dec}", "extcodehash")
        elif op == 0x3B:
            a = stack.pop(0)
            code = fresh(f"xc{ins.pc}", "ByteArray")
            found = require(f"hx{ins.pc}", f"{state}.getCode ({state}.getAccount "
                                           f"(toAddressMasked {a})).codeHash = .ok {code}")
            stack.insert(0, f"(BitVec.ofNat 256 {code}.size)")
            obtain(after, f"{before}.extcodesize {dec} {found}", "extcodesize")
        elif op == 0x40:
            n = stack.pop(0)
            stack.insert(0, f"(blockHash msg.blockEnv.blockHashes msg.blockEnv.number {to_nat(n)})")
            emit(f"  have {after} := {before}.blockhash {dec}", "blockhash")
            costs.append(20)
        elif op == 0x5A:
            if existential:
                gas_word = f"gasWord{len(existential_words)}"
                existential_words.append(gas_word)
                stack.insert(0, gas_word)
                # the counter is hidden behind an existential; the witness is inferred
                emit(f"  have {after} := {before}.gas {dec} {ov}", "gas")
            else:
                counter = f"C + ({block_cost(costs)})" if costs else "C"
                stack.insert(0, f"(BitVec.ofNat 256 (g - ({counter} + 2)))")
                emit(f"  have {after} := (RD.normalizeCounters (C' := {counter}) {before} "
                     f"{COUNTER_TACTIC}).gas {dec} {ov}", "gas")
            costs.append(2)
        elif op == 0x5B:
            emit(f"  have {after} := {before}.jumpdest {dec}", "jumpdest")
            costs.append(1)
        elif op == 0x56:
            dest = stack.pop(0)
            valid = valid_jump(dest)
            emit(f"  have {after} := {before}.jump {dec} __VALID__", "jump", valid)
            pc = to_nat(dest)
            costs.append(8)
        elif op == 0x57:
            dest, cond = stack.pop(0), stack.pop(0)
            if branch == "taken":
                hcond = require("hcond", f"{cond} ≠ 0")
                valid = valid_jump(dest)
                emit(f"  have {after} := {before}.jumpiT {dec} {hcond} __VALID__", "jumpiT", valid)
                pc = to_nat(dest)
            elif branch == "fallthrough":
                hcond = require("hcond", f"{cond} = 0")
                emit(f"  have {after} := {before}.jumpiNT {dec} {hcond}", "jumpiNT")
            else:
                raise AssertionError("JUMPI requires a branch")
            costs.append(10)
        elif 0xA0 <= op <= 0xA4:
            n = op - 0xA0
            off, length = stack.pop(0), stack.pop(0)
            for _ in range(n):
                stack.pop(0)
            hs = require(statics, "msg.isStatic = false")
            costs += [f"logCost {n} {length}", f"growCost {mem} [({off}, {length})]"]
            mem = f"(grow {mem} [({off}, {length})])"
            emit(f"  have {after} := {before}.log{n} {dec} {hs}", f"log{n}")
        elif op == 0x00:
            emit(f"  exact {before}.stop {dec}", "stop")
            terminal = f"RDret fork msg e0 {state} .empty"
        elif op == 0xFE:
            emit(f"  exact RD.invalid {before} __INVLT__ __INVB__", "invalid")
            terminal = "RDinvalid fork msg e0"
        elif op == 0xF3:
            off, length = stack.pop(0), stack.pop(0)
            out = fresh("out", "ByteArray")
            hold = require("hret", f"Holds {mem} {to_nat(off)} {out}")
            size = require("hretsize", f"{out}.size = {to_nat(length)}")
            emit(f"  exact {before}.retHolds {dec} {hold} {size}", "retHolds")
            terminal = f"RDret fork msg e0 {state} {out}"
        elif op == 0xFD:
            emit(f"  exact RD.genRev {before} {dec}", "genRev")
            terminal = "RDrev fork msg e0"
        else:
            raise ValueError(f"no generator rule for {ins.name} at pc {ins.pc}")

        if terminal is not None:
            break
        if op != 0x56 and not (op == 0x57 and branch == "taken"):
            pc = str(ins.pc + ins.size)
        max_stack_prefix = max(max_stack_prefix, len(stack))

    return Summary(initial, stack, mem, state, pc, costs, steps, existential, terminal,
                   extra_hypotheses, extra_vars, branch, max_stack_prefix, existential_words,
                   f"r{rno}", jump_target, min_fork)


@dataclass(frozen=True)
class Disassembly:
    """The disassembly of a contract, for generating rule chains.

    ``module`` is the namespace of the bytecode file (`<M>.Bytecode` or `<M>.CreationBytecode`)
    and ``import_module`` the Lean module to import, if it has a different name.  ``where`` maps
    the offset of an instruction to the offset of its section and its index in that section.
    ``since`` maps the offset of a section to the latest fork that adds one of its instructions
    (the `sinceLe` check of `decodes_code`).
    """
    module: str
    where: dict[int, tuple[int, int]]
    # `tail` for creation code, `suffix` for a Vyper runtime, `None` if nothing follows the code
    tail: str | None = None
    # with a tail, sections from this offset on are not covered (`lim` in the bytecode file)
    limit: int | None = None
    # the number of complete instructions in the section at `limit` (see `decodes_last`)
    last_count: int = 0
    import_module: str | None = None
    since: dict[int, str] = field(default_factory=dict)
    # the fork bound of the first `last_count` instructions of the section at `limit`
    last_since: str = "frontier"

    @property
    def lean_import(self) -> str:
        return self.import_module or self.module

    @staticmethod
    def of(module: str, code: bytes, tail: str | None = None,
           import_module: str | None = None) -> "Disassembly":
        where = section_positions(code)
        since: dict[int, str] = {}
        for pc, (section, _) in where.items():
            fork = op_since(code[pc])
            if fork_index(fork) > fork_index(since.get(section, "frontier")):
                since[section] = fork
            else:
                since.setdefault(section, "frontier")
        limit = None
        last_count = 0
        last_since = "frontier"
        if tail is not None:
            ends: dict[int, int] = {}
            for pc, (section, _) in where.items():
                op = code[pc]
                ends[section] = pc + 1 + (op - 0x5F if 0x60 <= op <= 0x7F else 0)
            limit = min((sec for sec, end in ends.items() if end > len(code)),
                        default=len(code) + 1)
            last_count = sum(1 for sec, _ in where.values() if sec == limit) - 1
            for pc, (section, index) in where.items():
                if section == limit and index < last_count and \
                        fork_index(op_since(code[pc])) > fork_index(last_since):
                    last_since = op_since(code[pc])
        return Disassembly(module, where, tail, limit, last_count, import_module, since,
                           last_since)


def lean_source(module: str) -> Path:
    """The source file of a module of this package."""
    return (ROOT / Path(*module.split("."))).with_suffix(".lean")


def disassembly_of_module(import_module: str, code: bytes,
                          tail: str | None = None) -> Disassembly:
    """The disassembly in the Lean module ``import_module``.  The namespace is read from the
    file, and is the module name if the file is not a bytecode file."""
    found = read_bytecode_file(lean_source(import_module))
    if found is not None and found.followed_by != tail:
        raise ValueError(f"the bytecode file {import_module} is followed by "
                         f"{found.followed_by!r}, the code mode by {tail!r}")
    return Disassembly.of(found.namespace if found else import_module, code, tail, import_module)


def directory_disassembly(directory: Path, module: str, code: bytes, creation: bool = False,
                          tail: str | None = None) -> Disassembly | None:
    """The disassembly of the runtime (`Bytecode.lean`) or creation code (`CreationBytecode.lean`)
    of a contract directory, or ``None`` if that file is missing or is not a bytecode file.
    ``tail`` has to match the file: creation code always has a `tail`, and a Vyper runtime with
    immutables has ``tail="suffix"``."""
    stem = "CreationBytecode" if creation else "Bytecode"
    found = read_bytecode_file(directory / f"{stem}.lean")
    if found is None:
        return None
    tail = "tail" if creation else tail
    if found.followed_by != tail:
        raise ValueError(f"{directory / stem}.lean is followed by {found.followed_by!r}, "
                         f"the code mode by {tail!r}")
    return Disassembly.of(found.namespace, code, tail, f"{module}.{stem}")


def bytecode_imports(directory: Path, module: str, creation: bool = False) -> list[str]:
    """The module of the directory's runtime (or creation) bytecode file, if the file exists."""
    stem = "CreationBytecode" if creation else "Bytecode"
    return [f"{module}.{stem}"] if (directory / f"{stem}.lean").exists() else []


def section_positions(code: bytes) -> dict[int, tuple[int, int]]:
    """Offset -> (section offset, index in section).  Sections start at 0 and at every JUMPDEST."""
    where: dict[int, tuple[int, int]] = {}
    pc = start = index = 0
    while pc < len(code):
        op = code[pc]
        if op == 0x5B and pc != 0:
            start, index = pc, 0
        where[pc] = (start, index)
        index += 1
        pc += 1 + (op - 0x5F if 0x60 <= op <= 0x7F else 0)
    return where


@dataclass(frozen=True)
class ChainFacts:
    """What the rule chain of a block takes from the disassembly.

    ``start`` is a proof of `Decodes fork code σ pc is` for the first instruction of the block.
    ``valid`` is a proof that the literal jump target is a valid jump destination, or ``None`` if
    the target is not a literal or does not start a section.  ``fork_hyp`` is a fork bound the
    block's section needs beyond the minimum fork, as a hypothesis ``(name, proposition)``.
    """
    start: str
    valid: str | None
    fork_hyp: tuple[str, str] | None = None


def chain_facts(block: list[Instruction], summary: Summary, disassembly: Disassembly | None,
                words: str, min_fork: str = DEFAULT_MIN_FORK) -> ChainFacts | None:
    """The facts for a block, or ``None`` if the disassembly does not cover it (or, for plain
    code, its section has an instruction newer than ``min_fork``: the chain then evaluates each
    decode with `op_at`).  ``words`` is the argument of the bytecode file's theorems
    (` immWords`, ` tail` or ` suffix`)."""
    if disassembly is None or block[0].pc not in disassembly.where:
        return None
    section, index = disassembly.where[block[0].pc]
    last = disassembly.limit is not None and section >= disassembly.limit
    if last:
        # the section that ends in a truncated push: only its complete instructions
        if section != disassembly.limit or index + len(block) > disassembly.last_count:
            return None
        fork = disassembly.last_since
    else:
        fork = disassembly.since.get(section, "frontier")
    hyp = None
    proof = "hF"
    if fork_index(fork) > fork_index(min_fork):
        if not words:
            return None
        proof = f"hF_{fork}"
        hyp = (proof, f"Fork.{fork} ≤ fork")
    if last:
        decodes = f"{disassembly.module}.decodes_last{words} {proof}"
    else:
        decodes = f"{disassembly.module}.decodes_code{words} {proof} (t := {section}) rfl"
    # the block starts inside a section (a JUMPI fall-through, or a long block that was split)
    start = (decodes if index == 0 and not last
             else f"({decodes}).drop {index} {block[0].pc} rfl")
    valid = None
    target = summary.jump_target
    if target is not None and disassembly.where.get(target, (None, None))[1] == 0:
        # the target starts a section, so it is a JUMPDEST
        valid = f"({disassembly.module}.jumpdest_code{words} (t := {target}) rfl rfl)"
    return ChainFacts(start, valid, hyp)


def peel_step(ins: Instruction) -> str:
    """The step past ``ins``: `next w rfl`, where `w` is its width."""
    return f"next {ins.size} rfl"


def chain_lines(block: list[Instruction], summary: Summary,
                facts: ChainFacts | None, valid: str | None = None) -> list[str]:
    """The rule chain with its decode facts filled in.  With ``facts`` they come from the
    disassembly, one instruction at a time; otherwise each is evaluated in the kernel at the
    minimum fork and lifted (`op_at hF`)."""
    lines = ["  have r0 := h"]
    if facts is not None:
        lines.append(f"  have d0 := {facts.start}")
    for k, step in enumerate(summary.steps):
        line = step.line
        if facts is not None:
            fills = {"__DEC__": f"d{k}.head", "__ARG__": f"d{k}.data",
                     "__INVLT__": f"d{k}.data.fst", "__INVB__": f"d{k}.data.snd"}
        else:
            fills = {"__DEC__": "(op_at hF)", "__ARG__": "(by decide +kernel)",
                     "__INVLT__": "(by decide)", "__INVB__": "(by decide +kernel)"}
        for key, value in fills.items():
            line = line.replace(key, value)
        if step.valid is not None:
            line = line.replace("__VALID__", (facts.valid if facts is not None and facts.valid
                                              else valid or step.valid))
        lines.append(line)
        if facts is not None and k + 1 < len(summary.steps):
            lines.append(f"  have d{k + 1} := d{k}.{peel_step(block[k])}")
    return lines


@dataclass(frozen=True)
class CodeMode:
    """How a summary names the code: the effective code term and the bytecode file's argument."""
    creation_code: bool = False
    immutable: bool = False
    runtime_suffix: bool = False
    layout_term: str | None = None

    def effective(self, code_term: str) -> str:
        if self.runtime_suffix:
            return f"({code_term} ++ suffix)"
        if self.immutable:
            return f"({self.layout_term}.runtime {code_term} immWords)"
        if self.creation_code:
            return f"({code_term} ++ tail)"
        return code_term

    @property
    def words(self) -> str:
        return (" tail" if self.creation_code else " suffix" if self.runtime_suffix
                else " immWords" if self.immutable else "")

    @property
    def plain(self) -> bool:
        return not (self.creation_code or self.immutable or self.runtime_suffix)


def render_summary(prefix: str, code_term: str, block: list[Instruction], summary: Summary,
                   creation_code: bool = False,
                   creation_code_size: int | None = None,
                   immutable_sites: dict[int, tuple[int, str]] | None = None,
                   layout_term: str | None = None,
                   runtime_suffix: bool = False,
                   disassembly: Disassembly | None = None,
                   jumpdests: set[int] | None = None) -> str:
    """One summary.  ``jumpdests`` are the JUMPDESTs of the code, which decide whether a literal
    jump target is valid when there is no disassembly."""
    del creation_code_size
    mode = CodeMode(creation_code, immutable_sites is not None, runtime_suffix, layout_term)
    name = summary_name(prefix, block, summary.branch)
    code = mode.effective(code_term)
    facts = chain_facts(block, summary, disassembly, mode.words, summary.min_fork)
    if facts is None and not mode.plain:
        raise ValueError(f"block at pc {block[0].pc}: creation, immutable and suffix modes take "
                         "their decode facts from the disassembly (--disassembly), which does "
                         "not cover this block")
    hyps = list(summary.extra_hypotheses)
    if facts is not None and facts.valid is not None:
        # the literal jump target is looked up in the disassembly
        hyps = [(hyp, term) for hyp, term in hyps if hyp != "hvalid"]
    valid = None
    no_jumpdest = (facts is None and summary.jump_target is not None and jumpdests is not None
                   and summary.jump_target not in jumpdests)
    if ((facts is not None and facts.valid is None or no_jumpdest)
            and summary.jump_target is not None and "hvalid" not in dict(hyps)):
        # a literal target that is no JUMPDEST: the jump fails, and the summary says so by its
        # hypothesis
        valid = "hvalid"
        hyps.append(("hvalid", f"isValidJumpDest (validJumpDestinations __CODE__) "
                               f"{summary.jump_target} = true"))
    if facts is not None and facts.fork_hyp is not None:
        hyps.insert(0, facts.fork_hyp)

    def fill(term: str) -> str:
        return term.replace("__CODE__", code)

    specs = summary_params(summary, creation_code, immutable_sites is not None, runtime_suffix)
    params = f"(hF : Fork.{summary.min_fork} ≤ fork) {render_binders(specs)}"
    assumptions: list[str] = []
    if any("(by rd_ov)" in step.line for step in summary.steps):
        assumptions.append(f"(hstack : R.length + {summary.max_stack_prefix} ≤ 1024)")
    assumptions.extend(f"({hyp} : {fill(term)})" for hyp, term in hyps)
    assumptions.append(f"(h : RD fork {code} msg g e0 {block[0].pc} {stack_term(summary.stack_in)} "
                       f"mem rdata st C)")
    call_args = ["hF"] + [a[1:].split(" ", 1)[0] for a in assumptions]

    final_defs: FinalValueDefs | None = None
    if summary.terminal:
        result = fill(summary.terminal)
    else:
        final_defs = render_final_value_defs(name, summary, code, creation_code,
                                             immutable_sites is not None, runtime_suffix)
        result_rd = (f"RD fork {code} msg g e0 {summary.pc} {final_defs.stack} "
                     f"{final_defs.memory} rdata {fill(summary.state)}")
        if summary.existential_counters:
            words = "".join(f"({w} : U256) " for w in summary.existential_words)
            result = f"∃ {words}(C' : Nat), C ≤ C' ∧ {result_rd} C'"
        else:
            result = f"{result_rd} (C + ({fill(block_cost(summary.costs))}))"

    lines: list[str] = []
    if final_defs is not None and final_defs.lines:
        lines += final_defs.lines + [""]
    lines += [f"/-- Automatically generated RD summary for bytecode block at pc {block[0].pc}. -/",
              f"theorem {name} {params}"]
    lines += [f"    {a}" for a in assumptions]
    chain = [fill(line) for line in chain_lines(block, summary, facts, valid)]
    if not any(term_mentions_name(line, "hF") for line in chain):
        # an `INVALID` decoded without the disassembly needs no fork
        head = next(i for i, line in enumerate(lines) if line.startswith(f"theorem {name} "))
        lines[head] = lines[head].replace("(hF : ", "(_hF : ", 1)
    lines.append(f"    : {result} := by")
    lines += chain
    if not summary.terminal:
        last = summary.last_cursor
        if summary.existential_counters:
            witnesses = ["_"] * len(summary.existential_words) + ["_", "by omega", last]
            lines.append(f"  exact ⟨{', '.join(witnesses)}⟩")
        else:
            lines.append(f"  exact RD.normalizeCounters {last} {COUNTER_TACTIC}")
        lines.append("")
        lines += render_packed_summary(name, params, assumptions, code, summary, final_defs,
                                       call_args)
    return "\n".join(lines)


def render_packed_summary(base_name: str, params: str, assumptions: list[str],
                          effective_code_term: str, summary: Summary,
                          final_defs: FinalValueDefs, call_args: list[str]) -> list[str]:
    """The summary with its final counter existential (`RD.pack`)."""
    result_rd = (f"RD fork {effective_code_term} msg g e0 {summary.pc} {final_defs.stack} "
                 f"{final_defs.memory} rdata {summary.state.replace('__CODE__', effective_code_term)}")
    words = "".join(f"({w} : U256) " for w in summary.existential_words)
    result = f"∃ {words}(C' : Nat), {result_rd} C'"
    call = f"{base_name} {' '.join(call_args)}"
    lines = ["/-- Packed RD summary for bytecode block with an abstract final counter. -/",
             f"theorem {base_name}_packed {params}"]
    lines += [f"    {a}" for a in assumptions]
    lines.append(f"    : {result} := by")
    if summary.existential_counters:
        ws = summary.existential_words
        lines.append(f"  obtain ⟨{', '.join(ws + ['C', '-', 'h'])}⟩ := {call}")
        lines.append(f"  exact ⟨{', '.join(ws + ['C', 'h'])}⟩")
    else:
        lines.append(f"  exact RD.pack ({call})")
    return lines


def unsupported_boundary_comment(ins: Instruction, code_size: int,
                                 min_fork: str = DEFAULT_MIN_FORK) -> str:
    successor = ins.pc + ins.size
    resume = (
        f" Summaries resume at pc {successor} from a fresh symbolic RD state."
        if successor < code_size and ins.opcode not in TERMINATORS else ""
    )
    why = ""
    if ins.complete and fork_index(op_since(ins.opcode)) > fork_index(min_fork):
        why = f" It is added at {op_since(ins.opcode)}, after the minimum fork {min_fork}."
    return (
        f"/- Unsupported instruction boundary at pc {ins.pc}: {ins.name} "
        f"(0x{ins.opcode:02x}).{why} No RD transition is asserted.{resume} -/"
    )


def generate_unit_records(code: bytes, prefix: str, code_term: str,
                          fail_on_unsupported: bool = False, keep_metadata: bool = False,
                          max_summary_instructions: int = MAX_SUMMARY_INSTRUCTIONS,
                          creation_code: bool = False,
                          immutable_sites: dict[int, tuple[int, str]] | None = None,
                          layout_term: str | None = None,
                          runtime_suffix: bool = False,
                          vyper_scalar_slots: dict[int, str] | None = None,
                          vyper_layout_term: str | None = None,
                          vyper_suffix_size: int | None = None,
                          disassembly: Disassembly | None = None,
                          min_fork: str = DEFAULT_MIN_FORK) -> list[GeneratedUnit]:
    """Generate theorem/comment units with index metadata and no module wrapper.

    ``vyper_scalar_slots``, ``vyper_layout_term`` and ``vyper_suffix_size`` are accepted for the
    callers of the old interface and ignored: Vyper suffix reads are stated with `Holds` by the
    generic summaries (MLOAD/RETURN hypotheses), see `Reasoning/VyperImmutables.lean`."""
    del vyper_scalar_slots, vyper_layout_term, vyper_suffix_size
    fork_index(min_fork)
    if runtime_suffix and (creation_code or immutable_sites is not None or layout_term is not None):
        raise ValueError("runtime suffix and other patch modes are separate")
    if immutable_sites is not None and not layout_term:
        raise ValueError("immutable mode requires an imported Lean layout term")
    if immutable_sites is not None and any(w != 32 for w, _ in immutable_sites.values()):
        raise ValueError("immutable mode covers 32-byte immutables only (the bytecode file's "
                         "`codeCheck`)")
    if (creation_code or runtime_suffix or immutable_sites is not None) and disassembly is None:
        raise ValueError("creation, immutable and suffix modes need --disassembly")
    if (disassembly is not None
            and (disassembly.tail is None) != (not (creation_code or runtime_suffix))):
        raise ValueError("disassembly mode: the bytecode file's tail does not match the code "
                         "mode")
    prefix = lean_ident(prefix)
    analyzed_code = code if keep_metadata else strip_solidity_metadata(code)
    discovered_blocks = blocks(disassemble(analyzed_code))
    unsupported = [
        ins for block in discovered_blocks for ins in block
        if not instruction_is_supported(ins, min_fork)
    ]
    if fail_on_unsupported and unsupported:
        found = ", ".join(
            f"pc {ins.pc}: {ins.name} (0x{ins.opcode:02x})" for ins in unsupported
        )
        raise ValueError(f"unsupported instructions: {found}")

    jumpdests = {ins.pc for ins in disassemble(code) if ins.opcode == 0x5B}
    units: list[GeneratedUnit] = []
    for block in discovered_blocks:
        for piece in bounded_supported_segments(block, max_summary_instructions, min_fork):
            if isinstance(piece, Instruction):
                units.append(GeneratedUnit(unsupported_boundary_comment(
                    piece, len(analyzed_code), min_fork)))
                continue
            branches: list[str | None] = (
                ["taken", "fallthrough"] if piece[-1].opcode == 0x57 else [None]
            )
            pcs = tuple(ins.pc for ins in piece)
            for branch in branches:
                summary = simulate(piece, branch, None, None, immutable_sites, runtime_suffix,
                                   min_fork)
                name = summary_name(prefix, piece, branch)
                try:
                    rendered = render_summary(prefix, code_term, piece, summary, creation_code,
                                              None, immutable_sites, layout_term, runtime_suffix,
                                              disassembly, jumpdests)
                except ValueError as error:
                    if disassembly is None:
                        raise
                    units.append(GeneratedUnit(
                        f"/- No summary for the block at pc {piece[0].pc}: {error}. -/"))
                    continue
                theorem_names = (name,) if summary.terminal else (name, f"{name}_packed")
                units.append(GeneratedUnit(rendered, theorem_names, pcs))
    return units


def generate_units(code: bytes, prefix: str, code_term: str,
                   fail_on_unsupported: bool = False, keep_metadata: bool = False,
                   max_summary_instructions: int = MAX_SUMMARY_INSTRUCTIONS,
                   creation_code: bool = False,
                   immutable_sites: dict[int, tuple[int, str]] | None = None,
                   layout_term: str | None = None,
                   runtime_suffix: bool = False,
                   vyper_scalar_slots: dict[int, str] | None = None,
                   vyper_layout_term: str | None = None,
                   vyper_suffix_size: int | None = None,
                   disassembly: Disassembly | None = None,
                   min_fork: str = DEFAULT_MIN_FORK) -> list[str]:
    """Generate theorem/comment units without a Lean module wrapper."""
    return [
        unit.text for unit in generate_unit_records(
            code, prefix, code_term, fail_on_unsupported, keep_metadata,
            max_summary_instructions, creation_code, immutable_sites, layout_term,
            runtime_suffix, vyper_scalar_slots, vyper_layout_term, vyper_suffix_size,
            disassembly, min_fork
        )
    ]


def render_module(prefix: str, imports: list[str], units: list[Unit],
                  creation_code: bool = False,
                  code_term: str | None = None,
                  immutable_sites: dict[int, tuple[int, str]] | None = None,
                  code: bytes | None = None,
                  layout_term: str | None = None,
                  runtime_suffix: bool = False,
                  max_rec_depth: int | None = None,
                  namespace: str | None = None,
                  disassembly: Disassembly | None = None) -> str:
    """Wrap generated units as an independently elaboratable Lean module."""
    del creation_code, code_term, immutable_sites, code, layout_term, runtime_suffix
    prefix = lean_ident(prefix)
    namespace = namespace or f"{prefix}Blocks"
    output = ["import Reasoning.Reach", "import Reasoning.Memory", "import Reasoning.JumpDest"]
    # a bytecode file that is also in `imports` is imported only once
    output.extend(f"import {module}" for module in imports
                  if disassembly is None or module != disassembly.lean_import)
    if disassembly is not None:
        output += [f"import {disassembly.lean_import}"]
    output += ["", f"namespace {namespace}", "",
               "open EthLib.Base EthLib.Execution.Evm Reasoning.Theory Reasoning.Reach",
               "open EthLib.Execution.Evm.Logic (Holds)",
               "open EthLib.Execution.State (TransactionState)", "",
               "variable {fork : Fork}", "",
               "/-- Closes a counter equation, reducing `(n : U256).toNat` literals if needed. -/",
               COUNTER_MACRO, ""]
    # block proofs look their section up in the tree
    output += [f"set_option maxRecDepth {max_rec_depth or 10000}", ""]
    for unit in units:
        output += [unit_text(unit), ""]
    output += [f"end {namespace}", ""]
    return "\n".join(output)


def generate(code: bytes, prefix: str, code_term: str, imports: list[str],
             fail_on_unsupported: bool = False, keep_metadata: bool = False,
             max_summary_instructions: int = MAX_SUMMARY_INSTRUCTIONS,
             creation_code: bool = False,
             immutable_sites: dict[int, tuple[int, str]] | None = None,
             layout_term: str | None = None,
             runtime_suffix: bool = False,
             namespace: str | None = None,
             disassembly: Disassembly | None = None,
             min_fork: str = DEFAULT_MIN_FORK) -> str:
    """Generate a single Lean module. Use ``write_outputs`` for file sharding."""
    units = generate_unit_records(code, prefix, code_term, fail_on_unsupported,
                                  keep_metadata, max_summary_instructions,
                                  creation_code, immutable_sites, layout_term,
                                  runtime_suffix, disassembly=disassembly, min_fork=min_fork)
    return render_module(prefix, imports, units, namespace=namespace, disassembly=disassembly)


def top_level_item_start(line: str) -> bool:
    return (
        line.startswith("/--")
        or line.startswith("/- Unsupported")
        or line.startswith("def ")
        or line.startswith("abbrev ")
        or line.startswith("noncomputable def ")
        or line.startswith("theorem ")
        or line.startswith("end ")
    )


def theorem_span(lines: list[str], theorem: str) -> tuple[int, int]:
    start = next(
        index for index, line in enumerate(lines)
        if re.match(rf"^theorem {re.escape(theorem)}\b", line)
    )
    end = len(lines)
    for index in range(start + 1, len(lines)):
        if top_level_item_start(lines[index]):
            end = index
            break
    while end > start + 1 and lines[end - 1] == "":
        end -= 1
    return start + 1, end


def find_unit_start(lines: list[str], unit: Unit, cursor: int) -> tuple[int, int]:
    unit_lines = unit_text(unit).splitlines()
    first_line = unit_lines[0]
    start = next(index for index in range(cursor, len(lines)) if lines[index] == first_line)
    return start + 1, start + len(unit_lines)


def module_index_entries(file_name: str, module_text: str,
                         units: list[Unit]) -> list[IndexEntry]:
    lines = module_text.splitlines()
    entries: list[IndexEntry] = []
    cursor = 0
    for unit in units:
        unit_start, cursor = find_unit_start(lines, unit, cursor)
        if not isinstance(unit, GeneratedUnit):
            continue
        for theorem in unit.theorem_names:
            _, end = theorem_span(lines, theorem)
            entries.append(IndexEntry(theorem, file_name, unit_start, end, unit.pcs))
    return entries


def render_index(entries: list[IndexEntry]) -> str:
    return "\n".join(
        f"{entry.theorem}\t{entry.file}:{entry.start_line}-{entry.end_line}\t"
        f"{' '.join(str(pc) for pc in entry.pcs)}"
        for entry in entries
    ) + ("\n" if entries else "")


def default_index_output(output: Path) -> Path:
    return output.with_suffix(".index")


def shard_units(units: list[Unit], shard_size: int) -> list[list[Unit]]:
    """Group units with at most ``shard_size`` summary theorems per group."""
    if shard_size <= 0:
        raise ValueError("shard size must be positive")
    shards: list[list[Unit]] = []
    current: list[Unit] = []
    summaries = 0
    for unit in units:
        is_summary = "/-- Automatically generated RD summary" in unit_text(unit)
        if is_summary and summaries == shard_size:
            shards.append(current)
            current = []
            summaries = 0
        current.append(unit)
        summaries += int(is_summary)
    if current or not shards:
        shards.append(current)
    return shards


def write_outputs(output: Path, prefix: str, imports: list[str], units: list[Unit],
                  shard_size: int | None, creation_code: bool = False,
                  code_term: str | None = None,
                  index_output: Path | None = None,
                  immutable_sites: dict[int, tuple[int, str]] | None = None,
                  code: bytes | None = None,
                  layout_term: str | None = None,
                  runtime_suffix: bool = False,
                  max_rec_depth: int | None = None,
                  namespace: str | None = None,
                  disassembly: Disassembly | None = None) -> list[Path]:
    index_entries: list[IndexEntry] = []
    if shard_size is None:
        module_text = render_module(prefix, imports, units, creation_code,
                                    code_term, immutable_sites, code, layout_term,
                                    runtime_suffix, max_rec_depth, namespace, disassembly)
        output.write_text(module_text, encoding="utf-8")
        index_entries.extend(module_index_entries(output.name, module_text, units))
        (index_output or default_index_output(output)).write_text(
            render_index(index_entries), encoding="utf-8"
        )
        return [output]

    shards = shard_units(units, shard_size)
    width = max(3, len(str(len(shards))))
    suffix = output.suffix or ".lean"
    paths: list[Path] = []
    for index, shard in enumerate(shards, 1):
        path = output.with_name(f"{output.stem}_{index:0{width}d}{suffix}")
        module_text = render_module(prefix, imports, shard, creation_code,
                                    code_term, immutable_sites, code, layout_term,
                                    runtime_suffix, max_rec_depth, namespace, disassembly)
        path.write_text(module_text, encoding="utf-8")
        index_entries.extend(module_index_entries(path.name, module_text, shard))
        paths.append(path)
    (index_output or default_index_output(output)).write_text(
        render_index(index_entries), encoding="utf-8"
    )
    return paths


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("bytecode", nargs="?", type=Path,
                        help="raw binary, hex text, or solc JSON; use - for stdin")
    parser.add_argument("--hex", dest="hex_bytecode", help="bytecode as a hexadecimal string")
    parser.add_argument("--name", required=True, help="Lean-safe prefix for generated declarations")
    parser.add_argument("--namespace", help="Lean namespace (default: NAMEBlocks)")
    parser.add_argument("--code-term", required=True,
                        help="ByteArray term provided by the imported bytecode module")
    parser.add_argument("--bytecode-import", required=True,
                        help="Lean module containing --code-term")
    parser.add_argument("--import", dest="imports", action="append", default=[],
                        help="additional Lean module import")
    parser.add_argument("--output", "-o", type=Path, required=True,
                        help="output .lean file; its stem is used for sharded filenames")
    parser.add_argument("--index-output", type=Path,
                        help="sidecar theorem index path (default: OUTPUT with .index suffix)")
    parser.add_argument("--shard-size", type=int,
                        help="maximum summary theorems per output file")
    parser.add_argument("--fail-on-unsupported", action="store_true",
                        help="reject bytecode containing an instruction without a generator rule")
    parser.add_argument("--allow-unsupported", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("--keep-metadata", action="store_true",
                        help="treat length-suffixed solc CBOR metadata bytes as executable code")
    parser.add_argument("--max-summary-instructions", type=int,
                        default=MAX_SUMMARY_INSTRUCTIONS,
                        help="split long supported runs after this many instructions (default: 64)")
    parser.add_argument("--min-fork", default=DEFAULT_MIN_FORK,
                        help="the summaries hold at every fork from this one on "
                             f"(an EthLib `Fork` constructor; default: {DEFAULT_MIN_FORK})")
    parser.add_argument("--creation-code", action="store_true",
                        help="quantify an arbitrary constructor-argument tail and summarize "
                             "--code-term ++ tail (needs --disassembly)")
    parser.add_argument("--layout-term",
                        help="imported Lean Layout term for immutable-aware runtime summaries "
                             "(needs --disassembly)")
    parser.add_argument("--disassembly",
                        help="Lean module of the code's bytecode file (scripts/gen_bytecode.py), "
                             "e.g. <M>.Bytecode: the summaries' rule chains take their decode "
                             "facts and literal jump destinations from its disassembly; its "
                             "namespace is read from the file")
    parser.add_argument("--runtime-suffix", action="store_true",
                        help="summarize template ++ arbitrary appended runtime data "
                             "(needs --disassembly)")
    args = parser.parse_args(argv)
    if (args.bytecode is None) == (args.hex_bytecode is None):
        parser.error("provide exactly one of BYTECODE or --hex")
    if args.creation_code and (args.layout_term is not None or args.runtime_suffix):
        parser.error("--creation-code and runtime patch modes are separate")
    if args.runtime_suffix and args.layout_term is not None:
        parser.error("--runtime-suffix and --layout-term are separate modes")
    try:
        fork_index(args.min_fork)
        code = (parse_bytecode_text(args.hex_bytecode) if args.hex_bytecode is not None
                else read_bytecode(args.bytecode, args.code_term))
        imports = [args.bytecode_import, *args.imports]
        layout_term = args.layout_term
        immutable_sites = (read_lean_layout(layout_term, imports, code)
                           if layout_term is not None else None)
        disassembly = (disassembly_of_module(args.disassembly, code,
                                             "tail" if args.creation_code else
                                             "suffix" if args.runtime_suffix else None)
                       if args.disassembly is not None else None)
        units = generate_unit_records(code, args.name, args.code_term,
                                      args.fail_on_unsupported, args.keep_metadata,
                                      args.max_summary_instructions,
                                      args.creation_code, immutable_sites,
                                      layout_term, args.runtime_suffix, disassembly=disassembly,
                                      min_fork=args.min_fork)
        paths = write_outputs(args.output, args.name, imports, units,
                              args.shard_size, args.creation_code, args.code_term,
                              args.index_output, immutable_sites, code,
                              layout_term, args.runtime_suffix, namespace=args.namespace,
                              disassembly=disassembly)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    if args.shard_size is not None:
        for path in paths:
            print(path)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
