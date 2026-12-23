#!/usr/bin/env bash
# Rebuild the source from this folder using the exact versions in lake-manifest.json.
# Requires Lean with Lake and Git. The optional first argument is a Lake package
# override file for an offline checkout of the exact pinned dependencies.
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD"
sha256sum -c input-checksums
args=()
if [[ $# -eq 1 ]]; then args+=("--packages=$(realpath "$1")"); fi
cd moufang_assoc
lake "${args[@]}" env lean --version
lake "${args[@]}" exe cache get $(cat "$root/modules.txt")
lake "${args[@]}" build
lake "${args[@]}" env leanchecker -v MoufangAssoc
lake "${args[@]}" env lean -R .. -o .lake/build/lib/lean/Audit.olean ../Audit.lean
lake "${args[@]}" env leanexport Audit -- $(cat "$root/targets.txt") > "$root/rebuilt.ndjson"
python3 "$root/checkexport.py" "$root/rebuilt.ndjson"
lake "${args[@]}" env leanchecker-paranoid --from-export "$root/rebuilt.ndjson"
if [[ "${RUN_NANODA:-0}" == 1 ]]; then
    lake "${args[@]}" env nanoda_bin "$root/nanoda.json" < "$root/rebuilt.ndjson"
fi
