#!/usr/bin/env python3
"""Focused checks for primitive RD summaries and the return-data copy rule."""

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_all_benchmark_blocks as benchmarks
import generate_rd_blocks as rd


def units(hex_code: str, **kwargs: object) -> str:
    return "\n".join(rd.generate_units(
        bytes.fromhex(hex_code), "sample", "sampleCode", keep_metadata=True, **kwargs
    ))


class GeneratorTests(unittest.TestCase):
    def test_unrelated_sequences_use_primitive_steps(self) -> None:
        rendered = units("60806040525f3560e01c")
        self.assertIn(".push1", rendered)
        self.assertIn(".mstoreW", rendered)
        self.assertIn(".calldataload", rendered)
        self.assertIn(".shr", rendered)
        self.assertNotIn("solcSummary", rendered)

    def test_cursor_uses_current_account_map_interface(self) -> None:
        rendered = units("5b00")
        self.assertIn("(hF : Fork.dencun ≤ fork)", rendered)
        self.assertIn("{st : TransactionState}", rendered)
        self.assertIn("(h : RD fork sampleCode msg g e0 0 R mem rdata st C)", rendered)
        self.assertIn(": RDret fork msg e0 st .empty", rendered)
        self.assertNotIn("UInt256", rendered)

    def test_sload_uses_current_map_operations(self) -> None:
        rendered = units("54")
        self.assertIn("st.getStorage msg.currentTarget (U256.toBeBytes x0)", rendered)
        # SLOAD is warm or cold: the block's counter is existential
        self.assertIn("obtain ⟨C1, hC1, r1⟩ := r0.sload (op_at hF) (by rd_ov)", rendered)
        self.assertIn("∃ (C' : Nat), C ≤ C' ∧ RD fork", rendered)

    def test_new_local_opcodes_and_transient_storage(self) -> None:
        rendered = units("600160025d60015c434445600360020553")
        for step in (".tstore", ".tload", ".number", ".prevrandao",
                     ".gaslimit", ".sdiv", "RD.genMstore8"):
            self.assertIn(step, rendered)
        self.assertIn("st.setTransientStorage msg.currentTarget", rendered)
        self.assertIn(".getTransientStorage msg.currentTarget", rendered)
        self.assertIn("(hstatic : msg.isStatic = false)", rendered)
        self.assertIn(".prevrandao (Nat.le_trans (by decide) hF)", rendered)
        self.assertNotIn("Unsupported instruction boundary", rendered)

    def test_cancun_arith_and_account_opcodes(self) -> None:
        rendered = units(
            "600360021d" "6001" "60ff1a" "600060800b"
            "60036002600108" "60036002600109"
            "600131" "60013f" "600140" "48"
            "6020600060405e" "60206000a0")
        for step in (".sar", ".byte", ".signextend", ".addmod", ".mulmod",
                     ".balance", ".extcodehash", ".blockhash", ".basefee",
                     "RD.genMcopy", ".log0"):
            self.assertIn(step, rendered)
        self.assertIn("(st.getAccount (toAddressMasked (1 : U256))).balance", rendered)
        self.assertIn("codeHashWord (st.getAccount", rendered)
        self.assertIn("blockHash msg.blockEnv.blockHashes msg.blockEnv.number", rendered)
        self.assertIn("(hstatic : msg.isStatic = false)", rendered)
        self.assertNotIn("Unsupported instruction boundary", rendered)
        # Without warm/cold operations the block keeps exact counters, so the MCOPY cost shows.
        rendered = units("6020600060405e")
        self.assertIn("RD.genMcopy", rendered)
        self.assertIn("3 * wordCount (32 : U256).toNat + growCost mem "
                      "[((0 : U256), (32 : U256)), ((64 : U256), (32 : U256))]", rendered)

    def test_osaka_clz_requires_the_fork(self) -> None:
        # Below the minimum fork that adds it, CLZ is a boundary.
        rendered = units("60011e60021e00")
        self.assertEqual(rendered.count("Unsupported instruction boundary"), 2)
        self.assertIn("It is added at fusaka", rendered)
        # From Fusaka on, two CLZs in one block that ends in STOP make a single summary, whose
        # one fork hypothesis serves every CLZ of the block.
        rendered = units("60011e60021e00", min_fork="fusaka")
        self.assertEqual(rendered.count("theorem sample_block_0 (hF : Fork.fusaka ≤ fork)"), 1)
        self.assertEqual(rendered.count(".clz (op_at hF)"), 2)
        self.assertNotIn("Unsupported instruction boundary", rendered)

    def test_immutable_mode_uses_deployed_code_and_symbolic_push(self) -> None:
        code = bytes([0x7F, *([0] * 32), 0x56])
        sites = rd.validate_immutable_sites(
            [{"offset": 1, "length": 32, "key": "owner"}], code)
        disassembly = rd.Disassembly.of("Contract.Bytecode", code)
        rendered = rd.generate(code, "imm", "template", ["Contract.Immutables"],
                               immutable_sites=sites, layout_term="Contract.layout",
                               disassembly=disassembly)
        self.assertIn("{immWords : String → U256}", rendered)
        self.assertIn("RD fork (Contract.layout.runtime template immWords) msg g e0", rendered)
        self.assertNotIn("def immutableLayout", rendered)
        self.assertIn("Contract.Bytecode.decodes_code immWords hF (t := 0) rfl", rendered)
        self.assertIn('.push32 (immWords "owner") d0.head d0.data', rendered)
        self.assertIn("(hvalid : isValidJumpDest (validJumpDestinations "
                      '(Contract.layout.runtime template immWords)) (immWords "owner").toNat = true)',
                      rendered)

    def test_disassembly_mode_peels_the_section(self) -> None:
        code = bytes.fromhex("60806040525f3560e01c5b5033ff")
        disassembly = rd.Disassembly.of("Sample.Bytecode", code)
        rendered = units(code.hex(), disassembly=disassembly)
        # first block: the section at 0, one instruction per rule
        self.assertIn("have d0 := Sample.Bytecode.decodes_code hF (t := 0) rfl\n",
                      rendered)
        self.assertIn("have r1 := r0.push1 (128 : U256) d0.head d0.data (by rd_ov)", rendered)
        self.assertIn("have d1 := d0.next 2 rfl", rendered)
        self.assertIn("have r3 := r2.mstoreW d2.head", rendered)
        self.assertIn("have d3 := d2.next 1 rfl", rendered)
        self.assertNotIn("op_at", rendered)
        self.assertNotIn("__DEC__", rendered)
        # the second block starts at the JUMPDEST at 10
        self.assertIn("have d0 := Sample.Bytecode.decodes_code hF (t := 10) rfl\n", rendered)
        self.assertEqual(rd.section_positions(code)[11], (10, 1))

    def test_disassembly_mode_enters_mid_section(self) -> None:
        # PUSH0; PUSH1 5; JUMPI; STOP; JUMPDEST; STOP: the fall-through block starts at instruction 3 of section 0
        code = bytes.fromhex("5f600557005b00")
        disassembly = rd.Disassembly.of("Sample.Bytecode", code)
        rendered = units(code.hex(), disassembly=disassembly)
        self.assertIn("(Sample.Bytecode.decodes_code hF (t := 0) rfl).drop 3 4 rfl", rendered)
        # the literal target of the taken branch is looked up in the disassembly
        self.assertIn(".jumpiT d2.head hcond (Sample.Bytecode.jumpdest_code (t := 5) rfl rfl)",
                      rendered)
        self.assertNotIn("op_at", rendered)

    def test_disassembly_mode_covers_transient_storage(self) -> None:
        # PUSH0; TLOAD; PUSH0; TSTORE; STOP
        code = bytes.fromhex("5f5c5f5d00")
        disassembly = rd.Disassembly.of("Sample.Bytecode", code)
        rendered = units(code.hex(), disassembly=disassembly)
        self.assertIn("Sample.Bytecode.decodes_code hF (t := 0) rfl", rendered)
        self.assertIn("hstatic", rendered)
        self.assertNotIn("op_at", rendered)

    def test_disassembly_mode_covers_mod_sdiv_mcopy(self) -> None:
        # PUSH0; PUSH0; MOD; PUSH0; SDIV; PUSH0; PUSH0; PUSH0; MCOPY; STOP
        code = bytes.fromhex("5f5f065f055f5f5f5e00")
        disassembly = rd.Disassembly.of("Sample.Bytecode", code)
        rendered = units(code.hex(), disassembly=disassembly)
        self.assertIn("Sample.Bytecode.decodes_code hF (t := 0) rfl", rendered)
        self.assertNotIn("op_at", rendered)

    def test_disassembly_mode_covers_byte(self) -> None:
        # PUSH0; PUSH0; BYTE; STOP
        code = bytes.fromhex("5f5f1a00")
        disassembly = rd.Disassembly.of("Sample.Bytecode", code)
        rendered = units(code.hex(), disassembly=disassembly)
        self.assertIn("Sample.Bytecode.decodes_code hF (t := 0) rfl", rendered)
        self.assertNotIn("op_at", rendered)

    def test_disassembly_mode_covers_sar_signextend_mulmod(self) -> None:
        # PUSH0; PUSH0; SAR; PUSH0; SIGNEXTEND; PUSH0; PUSH0; MULMOD; STOP
        code = bytes.fromhex("5f5f1d5f0b5f5f0900")
        disassembly = rd.Disassembly.of("Sample.Bytecode", code)
        rendered = units(code.hex(), disassembly=disassembly)
        self.assertIn("Sample.Bytecode.decodes_code hF (t := 0) rfl", rendered)
        self.assertNotIn("op_at", rendered)

    def test_disassembly_mode_covers_exp(self) -> None:
        # PUSH0; PUSH0; EXP; STOP
        code = bytes.fromhex("5f5f0a00")
        disassembly = rd.Disassembly.of("Sample.Bytecode", code)
        rendered = units(code.hex(), disassembly=disassembly)
        self.assertIn("Sample.Bytecode.decodes_code hF (t := 0) rfl", rendered)
        self.assertNotIn("op_at", rendered)

    def test_disassembly_mode_covers_basefee_and_mstore8(self) -> None:
        # BASEFEE; PUSH0; MSTORE8; STOP
        code = bytes.fromhex("485f5300")
        disassembly = rd.Disassembly.of("Sample.Bytecode", code)
        rendered = units(code.hex(), disassembly=disassembly)
        self.assertIn("Sample.Bytecode.decodes_code hF (t := 0) rfl", rendered)
        self.assertNotIn("op_at", rendered)

    def test_disassembly_mode_copies_the_whole_return_data(self) -> None:
        # RETURNDATASIZE; PUSH0; PUSH0; RETURNDATACOPY; RETURNDATASIZE; PUSH0; REVERT
        code = bytes.fromhex("3d5f5f3e3d5ffd")
        disassembly = rd.Disassembly.of("Sample.Bytecode", code)
        rendered = units(code.hex(), disassembly=disassembly)
        # the guard of a full copy is a hypothesis (it needs `rdata.size < 2 ^ 256`)
        self.assertIn("(hguard3 : 0 + (BitVec.ofNat 256 rdata.size).toNat ≤ rdata.size)",
                      rendered)
        self.assertNotIn("op_at", rendered)

    def test_disassembly_mode_keeps_the_statement(self) -> None:
        code = "60806040525f3560e01c"
        disassembly = rd.Disassembly.of("Sample.Bytecode", bytes.fromhex(code))
        statement = lambda text: text.split(" := by")[0]
        self.assertEqual(statement(units(code)), statement(units(code, disassembly=disassembly)))

    def test_disassembly_mode_needs_a_tail_for_creation_code(self) -> None:
        disassembly = rd.Disassembly("Sample.Bytecode", {})
        with self.assertRaises(ValueError):
            units("6000", creation_code=True, disassembly=disassembly)

    def test_disassembly_mode_for_creation_code_passes_the_tail(self) -> None:
        code = bytes.fromhex("5b600356")
        disassembly = rd.Disassembly.of("Sample.CreationBytecode", code, "tail")
        rendered = units(code.hex(), creation_code=True, disassembly=disassembly)
        self.assertIn("{tail : ByteArray}", rendered)
        self.assertIn("Sample.CreationBytecode.decodes_code tail hF (t := 0) rfl", rendered)
        # 3 does not start a section, so `hvalid` stays
        self.assertIn("(hvalid : isValidJumpDest (validJumpDestinations (sampleCode ++ tail)) 3 "
                      "= true)", rendered)
        self.assertIn(".jump d2.head hvalid", rendered)
        self.assertNotIn("op_at", rendered)

    def test_disassembly_mode_enters_a_cut_short_last_section_through_its_prefix(self) -> None:
        # JUMPDEST, POP, then a PUSH2 with only one data byte
        code = bytes.fromhex("5b506100")
        disassembly = rd.Disassembly.of("Sample.CreationBytecode", code, "tail")
        self.assertEqual((disassembly.limit, disassembly.last_count), (0, 2))
        rendered = units(code.hex(), creation_code=True, disassembly=disassembly)
        self.assertIn("(Sample.CreationBytecode.decodes_last tail hF).drop 0 0 rfl", rendered)
        self.assertNotIn("op_at", rendered)

    def test_disassembly_mode_proves_literal_jump_targets(self) -> None:
        # PUSH1 3; JUMP; JUMPDEST; then a jump through a stack word
        code = bytes.fromhex("6003565b56")
        disassembly = rd.Disassembly.of("Sample.Bytecode", code)
        rendered = units(code.hex(), disassembly=disassembly)
        first, second = rendered.split("theorem sample_block_3 ")
        # a literal target needs no hypothesis, also in the packed form
        self.assertNotIn("hvalid", first)
        self.assertIn(".jump d1.head (Sample.Bytecode.jumpdest_code (t := 3) rfl rfl)", first)
        # a target taken from the stack still needs it
        self.assertIn("(hvalid : isValidJumpDest (validJumpDestinations sampleCode) x0.toNat = true)",
                      second)
        self.assertIn(".jump d1.head hvalid", second)
        # without a disassembly a literal JUMPDEST target is proved by `jump_dest`
        self.assertIn(".jump (op_at hF) (by jump_dest)", units(code.hex()))

    def test_bytecode_file_is_imported_once_under_its_namespace(self) -> None:
        # `Bytecode.lean` also defines the bytecode constant, so it is imported only once
        code = bytes.fromhex("6003565b00")
        disassembly = rd.Disassembly.of("Sample.Bytecode", code, None, "Sample.Bytecode")
        units_ = rd.generate_unit_records(code, "sample", "Sample.sampleBytecode",
                                          disassembly=disassembly)
        text = rd.render_module("sample", ["Sample.Bytecode", "Other"], units_,
                                disassembly=disassembly)
        imports = [line for line in text.splitlines() if line.startswith("import ")]
        self.assertEqual(imports, ["import Reasoning.Reach", "import Reasoning.Memory",
                                   "import Reasoning.JumpDest", "import Other",
                                   "import Sample.Bytecode"])
        self.assertIn("Sample.Bytecode.jumpdest_code (t := 3) rfl rfl", text)

    def test_directory_disassembly_by_content(self) -> None:
        root = Path(__file__).resolve().parent.parent
        morpho = root / "Benchmarks/Morpho/MorphoBlue"
        module = "Benchmarks.Morpho.MorphoBlue"
        runtime = bytes.fromhex((morpho / "runtime.hex").read_text().strip())
        disassembly = rd.directory_disassembly(morpho, module, runtime)
        self.assertEqual((disassembly.module, disassembly.lean_import, disassembly.tail),
                         (f"{module}.Bytecode", f"{module}.Bytecode", None))
        creation = bytes.fromhex((morpho / "creation.hex").read_text().strip())
        ctor = rd.directory_disassembly(morpho, module, creation, creation=True)
        self.assertEqual((ctor.module, ctor.lean_import, ctor.tail),
                         (f"{module}.CreationBytecode", f"{module}.CreationBytecode", "tail"))
        self.assertEqual(rd.bytecode_imports(morpho, module), [f"{module}.Bytecode"])
        self.assertEqual(rd.bytecode_imports(morpho, module, creation=True),
                         [f"{module}.CreationBytecode"])
        # a directory without the file has no disassembly and nothing to import
        empty = root / "Examples/CtorStore"
        self.assertIsNone(rd.directory_disassembly(empty, "Examples.CtorStore", b"", creation=True))
        self.assertEqual(rd.bytecode_imports(empty, "Examples.CtorStore", creation=True), [])
        # the command line's `--disassembly <module>` reads the namespace from the file
        self.assertEqual(rd.disassembly_of_module(f"{module}.Bytecode", runtime).module,
                         f"{module}.Bytecode")

    def test_immutable_mode_requires_imported_layout_term(self) -> None:
        with self.assertRaisesRegex(ValueError, "imported Lean layout term"):
            rd.generate(bytes.fromhex("5b00"), "imm", "template", [],
                        immutable_sites={})

    def test_runtime_suffix_reads_appended_data_symbolically(self) -> None:
        # CODECOPY reads 32 bytes starting at the end of the 10-byte template.
        code = bytes.fromhex("6020600a600039600051")
        rendered = rd.generate(code, "suffix", "template", [], runtime_suffix=True,
                               disassembly=rd.Disassembly.of("T.Bytecode", code, "suffix"))
        self.assertIn("{suffix : ByteArray}", rendered)
        self.assertIn("RD fork (template ++ suffix) msg g e0", rendered)
        self.assertIn("bufferRead (template ++ suffix) 10 32", rendered)
        self.assertIn("T.Bytecode.decodes_code suffix hF (t := 0) rfl", rendered)
        # the loaded word is named, and its bytes are a hypothesis
        self.assertIn(".mloadHolds d5.head hm9", rendered)
        self.assertNotIn("immWords", rendered)
        self.assertNotIn("Layout.runtime", rendered)

    def test_runtime_suffix_covers_codesize(self) -> None:
        rendered = rd.generate(bytes.fromhex("38"), "suffix", "template", [],
                               runtime_suffix=True,
                               disassembly=rd.Disassembly.of("T.Bytecode", bytes.fromhex("38"),
                                                             "suffix"))
        self.assertIn("(template ++ suffix).size", rendered)
        self.assertIn("(suffix := suffix)", rendered)

    def test_runtime_suffix_is_exclusive_with_splicing(self) -> None:
        with self.assertRaisesRegex(ValueError, "separate"):
            rd.generate(bytes.fromhex("5b00"), "suffix", "template", [],
                        runtime_suffix=True, immutable_sites={},
                        layout_term="Contract.layout")

    def test_immutable_layout_rejects_non_push_payload(self) -> None:
        with self.assertRaisesRegex(ValueError, "not a PUSH32 payload"):
            rd.validate_immutable_sites(
                [{"offset": 2, "length": 32, "key": "owner"}],
                bytes([0x7F, *([0] * 32)]))

    def test_immutable_layout_rejects_width_mismatched_to_opcode(self) -> None:
        with self.assertRaisesRegex(ValueError, "not a PUSH20 payload"):
            rd.validate_immutable_sites(
                [{"offset": 1, "length": 20, "key": "owner"}],
                bytes([0x7F, *([0] * 32)]))
        with self.assertRaisesRegex(ValueError, "length 20 or 32"):
            rd.validate_immutable_sites(
                [{"offset": 1, "length": 21, "key": "owner"}],
                bytes([0x74, *([0] * 21)]))

    def test_immutable_layout_accepts_push20(self) -> None:
        code = bytes([0x73, *([0] * 20), 0x50, 0x00])
        sites = rd.validate_immutable_sites(
            [{"offset": 1, "length": 20, "key": "owner"}], code)
        self.assertEqual(sites, {1: (20, "owner")})
        # the bytecode file's immutable facts cover 32-byte sites only
        with self.assertRaisesRegex(ValueError, "32-byte immutables only"):
            rd.generate(code, "imm20", "template", ["Contract.Immutables"],
                        immutable_sites=sites, layout_term="Contract.layout",
                        disassembly=rd.Disassembly.of("Contract.Bytecode", code))

    def test_full_copy_variants_discharge_guard(self) -> None:
        variants = (
            "3d5f5f3e", "3d5f803e", "3d5f60003e", "3d60005f3e",
            "3d6000803e", "3d600060003e", "3d6100005f3e",
            "3d5f6100003e", "3d610000803e", "3d610000620000003e",
        )
        for code in variants:
            with self.subTest(code=code):
                rendered = units(code)
                self.assertIn(".returndatasize", rendered)
                self.assertIn("RD.genReturndatacopy", rendered)
                self.assertIn("(BitVec.ofNat 256 rdata.size).toNat ≤ rdata.size)", rendered)
                self.assertNotIn("genReturndatacopyFull", rendered)

    def test_generic_copy_keeps_semantic_guard(self) -> None:
        rendered = units("3e")
        self.assertIn("(hguard0 :", rendered)
        self.assertIn("RD.genReturndatacopy", rendered)

    def test_every_push_width_has_a_generator_step(self) -> None:
        for width in range(1, 33):
            with self.subTest(width=width):
                code = bytes([0x5F + width, *([width] * width)])
                rendered = "\n".join(rd.generate_units(
                    code, "push", "pushCode", keep_metadata=True,
                    fail_on_unsupported=True,
                ))
                self.assertIn(f"have r1 := r0.push{width} ", rendered)
                self.assertNotIn("Unsupported instruction boundary", rendered)

    def test_incomplete_push_is_explicit_boundary(self) -> None:
        rendered = units("7f01")
        self.assertIn("Unsupported instruction boundary at pc 0: push32", rendered)

    def test_copy_is_not_split_by_small_bound(self) -> None:
        rendered = units("3d5f5f3e", max_summary_instructions=2)
        self.assertEqual(1, rendered.count("/-- Automatically generated RD summary"))
        self.assertIn("RD.genReturndatacopy r3 (op_at hF) hguard3", rendered)

    def test_creation_mode_lifts_concrete_decodes(self) -> None:
        code = bytes.fromhex("600100")
        with self.assertRaisesRegex(ValueError, "need --disassembly"):
            rd.generate(code, "sample", "sampleCode", ["Sample.Bytecode"], keep_metadata=True,
                        creation_code=True)
        rendered = rd.generate(code, "sample", "sampleCode", ["Sample.Bytecode"],
                               keep_metadata=True, creation_code=True,
                               disassembly=rd.Disassembly.of("Sample.CreationBytecode", code,
                                                             "tail"))
        self.assertIn("Sample.CreationBytecode.decodes_code tail hF (t := 0) rfl", rendered)
        self.assertIn("RD fork (sampleCode ++ tail)", rendered)

    def test_creation_jump_destination_substitutes_codecopy_source(self) -> None:
        from bytecode_io import read_bytecode
        creation = read_bytecode(Path(__file__).resolve().parent.parent /
                                 "Examples/VyperImmutable/creation.hex")
        rendered = "\n".join(rd.generate_units(
            creation, "sample", "sampleCode", creation_code=True,
            disassembly=rd.Disassembly.of("Sample.CreationBytecode", creation, "tail")))
        # a jump through a loaded word is checked against the code with its tail
        self.assertIn("(hvalid : isValidJumpDest (validJumpDestinations (sampleCode ++ tail)) m",
                      rendered)
        self.assertNotIn("__CODE__", rendered)

    def test_index_covers_generated_theorems(self) -> None:
        records = rd.generate_unit_records(bytes.fromhex("6001"), "sample", "sampleCode",
                                           keep_metadata=True)
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp) / "Blocks.lean"
            rd.write_outputs(output, "sample", ["Sample.Bytecode"], records, None)
            index = output.with_suffix(".index").read_text()
            self.assertIn("sample_block_0\tBlocks.lean:", index)
            self.assertIn("sample_block_0_packed\tBlocks.lean:", index)

    def test_shards_and_index_refer_to_same_files(self) -> None:
        records = rd.generate_unit_records(bytes.fromhex("5b5b"), "sample", "sampleCode",
                                           keep_metadata=True)
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp) / "Blocks.lean"
            shards = rd.write_outputs(output, "sample", ["Sample.Bytecode"], records, 1)
            self.assertEqual(2, len(shards))
            index = output.with_suffix(".index").read_text()
            for shard in shards:
                self.assertIn(shard.name + ":", index)

    def test_contract_variants_can_share_summary_prefix(self) -> None:
        records = rd.generate_unit_records(bytes.fromhex("5b5b"), "sample", "sampleCode",
                                           keep_metadata=True)
        for shard_size in (None, 1):
            with self.subTest(shard_size=shard_size), tempfile.TemporaryDirectory() as tmp:
                for variant in ("Main", "Alternate"):
                    namespace = f"Sample.{variant}.RuntimeBlocks"
                    output = Path(tmp) / f"{variant}.lean"
                    paths = rd.write_outputs(output, "sample", ["Sample.Bytecode"], records,
                                             shard_size, namespace=namespace)
                    for path in paths:
                        rendered = path.read_text()
                        self.assertIn(f"namespace {namespace}\n", rendered)
                        self.assertIn(f"end {namespace}\n", rendered)
                        self.assertIn("theorem sample_block_", rendered)
                        self.assertNotIn("namespace sampleBlocks\n", rendered)


def minimal_bytecode_file(module: str, constant: str, layout: str | None = None,
                          layout_import: str | None = None) -> str:
    """Just enough of a bytecode file (`gen_bytecode.py`) for the benchmark discovery."""
    imports = f"import {layout_import}\n" if layout_import else ""
    sites = f"(siteNumbers {layout}.sites names)" if layout else "[]"
    facts = (f"theorem _root_.sampleBlocks.immutableTemplate_size : {constant}.size = 1 := by\n"
             "  decide +kernel\n\n" if layout else "")
    return (f"{imports}import Reasoning.Disassembly.Facts\n\n"
            f"def {constant} : ByteArray := ⟨#[0x00]⟩\n\nnamespace {module}.Bytecode\n\n"
            "noncomputable def tree : EVM.Disassembly.Tree :=\n"
            f"  eval% EVM.Disassembly.Tree.ofSections (sectionsOf {constant} {sites})\n\n"
            f"{facts}end {module}.Bytecode\n")


class BenchmarkInputTests(unittest.TestCase):
    def test_discovery_is_independent_of_temporary_scaffolds(self) -> None:
        for with_scaffolds in (False, True):
            with self.subTest(with_scaffolds=with_scaffolds), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp) / "Benchmarks"
                expected = [root / "Dss/End/Bytecode.lean",
                            root / "UniswapV3/Pool/Bytecode.lean"]
                paths = expected + ([root / "Scaffolds/Temporary/Bytecode.lean"]
                                    if with_scaffolds else [])
                for path in reversed(paths):
                    path.parent.mkdir(parents=True)
                    path.write_text(minimal_bytecode_file("M", "M.mBytecode"), encoding="utf-8")
                # a Bytecode.lean that is not a bytecode file is not a benchmark
                (root / "Other").mkdir()
                (root / "Other/Bytecode.lean").write_text("-- not a bytecode file\n")
                self.assertEqual(benchmarks.benchmark_paths(root), expected)

    def test_inputs_come_from_the_bytecode_file(self) -> None:
        # the constant, blocks namespace and layout come from the bytecode file
        for layout, layout_import in ((None, None),
                                      ("Sample.Immutables.immutableLayout", "Benchmarks.Sample.Immutables"),
                                      ("Sample.immutableLayout", "Benchmarks.Sample.ImmutableCode")):
            with self.subTest(layout=layout), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                path = root / "Benchmarks/Sample/Bytecode.lean"
                path.parent.mkdir(parents=True)
                path.write_text(minimal_bytecode_file("Benchmarks.Sample", "Sample.sampleBytecode",
                                                      layout, layout_import), encoding="utf-8")
                with patch.object(benchmarks, "ROOT", root):
                    file, module, layout_module = benchmarks.benchmark_inputs(path)
                self.assertEqual((file.bytecode, module, layout_module, file.layout,
                                  file.blocks),
                                 ("Sample.sampleBytecode", "Benchmarks.Sample.Bytecode",
                                  layout_import, layout, "sampleBlocks" if layout else None))

if __name__ == "__main__":
    unittest.main()
