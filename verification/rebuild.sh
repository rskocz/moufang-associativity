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
lake "${args[@]}" exe cache get $(cat "$root/modules.txt") Mathlib.GroupTheory.Perm.Cycle.Type Mathlib.GroupTheory.Subgroup.Centralizer
lake "${args[@]}" build
flags=()
if [[ "${RUN_NANODA:-0}" == 1 ]]; then flags+=(--nanoda); fi
lake "${args[@]}" env python3 "$root/research.py" --local "${flags[@]}"
lake "${args[@]}" env lean -R .. ../Degree21Check.lean
