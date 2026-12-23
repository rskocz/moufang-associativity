"""Run the extra degree checks and compare re-exported proof bytes with the archive.
Run in the prepared Lake environment after building all the research modules.
"""
from pathlib import Path
import hashlib
import os
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
import research
import single

project = Path(os.getenv("MOUFANG_BUILT_PROJECT", Path(__file__).resolve().parent / "moufang_assoc"))
os.environ["ELAN_TOOLCHAIN"] = research.PIN


def main():
    subprocess.run(["lean", "-R", "..", "../Degree21Check.lean"], cwd=project, check=True)
    checks = (
        ("Single", [single.TARGET], single.RAW, single.inspect),
        ("Research", research.EXPECTED, research.RAW, research.inspect),
    )
    with tempfile.TemporaryDirectory() as tmp:
        for name, targets, expected, inspect in checks:
            path = Path(tmp) / (name + ".ndjson")
            with path.open("wb") as f:
                subprocess.run(["leanexport", "TableCheck", "--", *targets],
                               cwd=project, check=True, stdout=f)
            inspect(path)
            h = hashlib.sha256()
            with path.open("rb") as f:
                for block in iter(lambda: f.read(2**20), b""):
                    h.update(block)
            print(name, "re-export SHA-256", h.hexdigest(), flush=True)
            if h.hexdigest() != expected:
                raise SystemExit(f"{name} differs from the archived export. "
                                 "This is a byte comparison. Replay the new terms separately.")
            print(name, "matches the archived uncompressed proof byte for byte.", flush=True)


if __name__ == "__main__":
    main()
