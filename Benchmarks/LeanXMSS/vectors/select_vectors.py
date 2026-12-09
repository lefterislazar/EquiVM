"""Write `<path> <output> <calldata hex>` lines for leanXMSS vector cases.

usage: select_vectors.py <vectors/leanxmss dir> <out file> [--all]

Without --all: every case of the `leanvm` suite, the first case of every other
(suite, family, output, fails) class of `cases.json`, and the valid signature at the last leaf.  The calldata is
`public_key ‖ message ‖ signature`, the input of the `leanxmss_test` wrapper.
"""
import json, sys

root, out = sys.argv[1].rstrip("/") + "/", sys.argv[2]
every = "--all" in sys.argv
cases = json.load(open(root + "cases.json"))["cases"]
seen, lines = set(), []
for c in cases:
    cls = (c["suite"], c["family"], c["output"], tuple(c["fails"]))
    if (not every and c["suite"] != "leanvm" and cls in seen
            and c["path"] != "verify/valid/leaf_ffffffff"):
        continue
    seen.add(cls)
    parts = open(root + c["path"] + "/data.yaml").read().split("'")
    key, message, signature = (parts[i].removeprefix("0x") for i in (1, 3, 5))
    output = {True: "true", False: "false", None: "null"}[c["output"]]
    lines.append(f"{c['path']} {output} {key}{message}{signature}")
open(out, "w").write("\n".join(lines) + "\n")
print(f"{len(lines)} cases")
