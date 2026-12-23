"""Restore the archived proof, preserving any existing local file."""
from pathlib import Path
import hashlib
import lzma
import os
import tempfile

root = Path(__file__).resolve().parent
dest = root / "prooftargets.ndjson"
digest = (root / "proof-checksums").read_text().split()[0]


def unpack():
    if dest.exists():
        print("Using existing export. Its checksum is verified by recheck.sh.")
        return
    hasher = hashlib.sha256()
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        partial = Path(tmp) / dest.name
        with lzma.open(str(dest) + ".xz", "rb") as src, partial.open("wb") as out:
            while True:
                block = src.read(1024 * 1024)
                if not block:
                    break
                out.write(block)
                hasher.update(block)
        if hasher.hexdigest() != digest:
            raise SystemExit("Uncompressed proof does not match proof-checksums.")
        os.link(partial, dest)
    print("Restored", dest.name)


if __name__ == "__main__":
    unpack()
