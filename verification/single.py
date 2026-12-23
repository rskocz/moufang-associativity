"""Check the certificate exported with moufang_associativity as its sole root."""
import argparse
import hashlib
import json
import lzma
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PIN = (ROOT / "moufang_assoc" / "lean-toolchain").read_text().strip()
PACKED = "6948d65040c49e640db3f2c14e7fece475f1dda87d408edaa299f02021f52559"
RAW = "dd4a56d6cc3aa30b85368f4e7d02c9809f37a18842f558d8c5f7313b4208a25e"
TARGET = "moufang_associativity"
PREFIX = "MoufangAssoc.Research."
REQUIRED = {PREFIX + n for n in (
    "counterexample", "Obstruction.exceptional", "Obstruction.ambiguity",
    "Changed.block", "SplitRows.total_failure", "BinaryBlocks.quarter",
    "BinaryBlocks.eighth", "Changed.half", "Changed.full_quarter",
    "BinaryBlocks.loss_budget", "Obstruction.no_degree",
    "Obstruction.impossible", "all_orders", "table_unconditional"
)} | {TARGET}
ABSENT = {"MoufangAssoc.GZPublishedInputs"} | {PREFIX + n for n in (
    "PaigeClassification", "finish_profile", "ProfileOrder", "table_profile"
)}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def checksum(path, digest):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(2**20), b""):
            h.update(block)
    if h.hexdigest() != digest:
        raise SystemExit("SHA-256 mismatch for " + str(path))


def inspect(path):
    names = {0: ""}
    theorems, axioms = set(), set()
    with path.open("rb") as f:
        if json.loads(next(f))["meta"]["lean"]["version"] != PIN.split(":v")[-1]:
            raise SystemExit("Incorrect Lean export version")
        for line in f:
            if line.startswith(b'{"in":'):
                entry = json.loads(line)
                part = entry.get("str") or entry["num"]
                pre = names[part["pre"]]
                last = str(part.get("str", part.get("i", part.get("num"))))
                names[entry["in"]] = (pre + "." if pre else "") + last
            elif line.startswith((b'{"thm":', b'{"axiom":')):
                kind, decl = next(iter(json.loads(line).items()))
                (axioms if kind == "axiom" else theorems).add(names[decl["name"]])
    if axioms != ALLOWED or REQUIRED - theorems:
        raise SystemExit(f"Axioms {axioms}, missing entries {REQUIRED - theorems}")
    present = ABSENT.intersection(names.values())
    if present:
        raise SystemExit(f"Unexpected names {present}")
    print(f"Root {TARGET}. Theorem entries {len(theorems)}. Axioms {sorted(axioms)}.")
    print("Present in export:", *sorted(REQUIRED), sep="\n  ")
    print("Absent from export:", *sorted(ABSENT), sep="\n  ", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    opt = parser.add_mutually_exclusive_group()
    opt.add_argument("--inspect", action="store_true", help="Check hashes and names only")
    opt.add_argument("--nanoda", action="store_true", help="Also verify with nanoda_bin")
    args = parser.parse_args()
    os.environ["ELAN_TOOLCHAIN"] = PIN
    with tempfile.TemporaryDirectory() as tmp:
        data = ROOT / "Single.ndjson.xz"
        path = Path(tmp) / "Single.ndjson"
        checksum(data, PACKED)
        with lzma.open(data, "rb") as src, path.open("wb") as dst:
            shutil.copyfileobj(src, dst)
        checksum(path, RAW)
        inspect(path)
        if args.inspect:
            print("Inspection only. No kernel was run.")
            return
        version = subprocess.check_output(["lean", "--version"], text=True).strip()
        print(version, flush=True)
        if "version " + PIN.split(":v")[-1] + "," not in version:
            raise SystemExit("Expected " + PIN)
        subprocess.run(["leanchecker-paranoid", "--from-export", str(path)], check=True)
        if args.nanoda:
            with path.open("rb") as f:
                subprocess.run(["nanoda_bin", str(ROOT / "single-nanoda.json")],
                               stdin=f, check=True)
        print("Single-theorem replay passed.")


if __name__ == "__main__":
    main()
