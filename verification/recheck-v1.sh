#!/usr/bin/env bash
# Check the archived export separately from rebuilding the Lean sources.
set -euo pipefail
cd "$(dirname "$0")"
mode="${1:-lean}"
case "$mode" in
  inspect|lean|nanoda|both) ;;
  *) echo 'Usage: bash recheck.sh [inspect|lean|nanoda|both]' >&2; exit 2 ;;
esac
sha256sum -c input-checksums
sha256sum -c compressed-checksum
python3 unpack.py
sha256sum -c proof-checksums
python3 checkexport.py
python3 checktables.py
if [[ "$mode" == inspect ]]; then
    echo 'Inspection complete. No proof checker was run in inspect mode.'
    exit 0
fi
if [[ "$mode" == lean || "$mode" == both ]]; then
    export ELAN_TOOLCHAIN="$(cat moufang_assoc/lean-toolchain)"
    version="$(lean --version)"
    echo "$version"
    case "$version" in
        *"version 4.37.0-rc1,"*) ;;
        *) echo 'Expected Lean 4.37.0-rc1 on PATH.' >&2; exit 1 ;;
    esac
    leanchecker-paranoid --from-export prooftargets.ndjson
fi
if [[ "$mode" == nanoda || "$mode" == both ]]; then
    nanoda_bin nanoda.json < prooftargets.ndjson
fi
