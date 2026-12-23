"""Replay the research export, or rebuild it using the pinned Lake project."""
import argparse
import hashlib
import json
import lzma
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PROJECT = ROOT / "moufang_assoc"
PIN = (PROJECT / "lean-toolchain").read_text().strip()
VERSION = PIN.split(":v")[-1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = (ROOT / "research-targets.txt").read_text().splitlines()
MODULES = (ROOT / "research-modules.txt").read_text().splitlines()
PACKED = "24ee8933194fb3d169a7f45e0e44e01543dcd311cdd1f46d8a44ac5f7065493b"
RAW = "c8e78015711fcf832ecd59cbcf89db7bbe11ed1b0fda290963b564f582a3e186"


def run(*args, **kwargs):
    return subprocess.run(args, cwd=PROJECT, check=True, **kwargs)


def checksum(path, digest):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(2**20), b""):
            h.update(block)
    if h.hexdigest() != digest:
        raise SystemExit("SHA-256 mismatch for " + str(path))


def inspect(path):
    found, axioms, names = set(), set(), {0: ""}
    with path.open("rb") as f:
        if json.loads(next(f))["meta"]["lean"]["version"] != VERSION:
            raise SystemExit("Incorrect Lean export version")
        for line in f:
            if line.startswith(b'{"in":'):
                entry = json.loads(line)
                part = entry.get("str") or entry["num"]
                pre = names[part["pre"]]
                segment = str(part.get("str", part.get("i", part.get("num"))))
                names[entry["in"]] = (pre + "." if pre else "") + segment
            elif line.startswith((b'{"thm":', b'{"axiom":')):
                kind, decl = next(iter(json.loads(line).items()))
                name = names[decl["name"]]
                if kind == "axiom":
                    axioms.add(name)
                elif name in EXPECTED:
                    found.add(name)
    missing = set(EXPECTED) - found
    if len(set(EXPECTED)) != 280 or missing or axioms != ALLOWED:
        raise SystemExit(f"Missing theorems {missing}, observed axioms {axioms}")
    print(f"Verified {len(found)} named theorem entries. Axioms {sorted(axioms)}", flush=True)


def rebuild(path):
    out = Path(".lake/build/lib/lean")
    run("lean", "-R", "..", "-o", str(out / "Audit.olean"), "../Audit.lean")
    for mod in MODULES:
        print("Compiling " + mod, flush=True)
        run("lean", "-o", str(out / (mod + ".olean")), mod + ".lean")
    run("lean", "ResearchAudit.lean")
    with path.open("wb") as f:
        run("leanexport", "TableCheck", "--", *EXPECTED, stdout=f)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="Rebuild original library and research")
    parser.add_argument("--local", action="store_true", help="Compile research in an existing Lake environment")
    parser.add_argument("--nanoda", action="store_true", help="Also verify with nanoda_bin")
    parser.add_argument("--inspect", action="store_true", help="Only check hashes, names and axiom list")
    opts = parser.parse_args()
    if (opts.build and opts.local) or (opts.inspect and (opts.build or opts.local or opts.nanoda)):
        parser.error("Choose one of --build, --local, --inspect or the default replay")
    os.environ["ELAN_TOOLCHAIN"] = PIN
    if opts.build:
        mods = (ROOT / "modules.txt").read_text().split()
        run("lake", "exe", "cache", "get", *mods, "Mathlib.GroupTheory.Perm.Cycle.Type",
            "Mathlib.GroupTheory.Subgroup.Centralizer")
        run("lake", "build")
        run("lake", "env", sys.executable, str(Path(__file__).resolve()), "--local",
            *(["--nanoda"] if opts.nanoda else []))
        return
    if not opts.inspect:
        ver = run("lean", "--version", stdout=subprocess.PIPE, text=True).stdout.strip()
        print(ver, flush=True)
        if "version " + VERSION + "," not in ver:
            raise SystemExit("Expected " + PIN)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Research.ndjson"
        if opts.local:
            rebuild(path)
        else:
            data = ROOT / "Research.ndjson.xz"
            checksum(data, PACKED)
            with lzma.open(data, "rb") as src, path.open("wb") as dst:
                shutil.copyfileobj(src, dst)
            checksum(path, RAW)
        inspect(path)
        if opts.inspect:
            print("Inspection only. No kernel was run.")
            return
        run("leanchecker-paranoid", "--from-export", str(path))
        if opts.nanoda:
            with path.open("rb") as f:
                run("nanoda_bin", str(ROOT / "research-nanoda.json"), stdin=f)
        print("Replay passed. Checked moufang_associativity for all finite nonassociative Moufang loops.")


if __name__ == "__main__":
    main()
