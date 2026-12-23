#!/usr/bin/env bash
# Replay the v2 multiplication-table theorem and check the finite examples.
set -euo pipefail
cd "$(dirname "$0")"
mode="${1:-lean}"
case "$mode" in
  inspect|lean|nanoda|both) ;;
  *) echo 'Usage: bash recheck.sh [inspect|lean|nanoda|both]' >&2; exit 2 ;;
esac
python3 checktables.py
case "$mode" in
  inspect) python3 single.py --inspect ;;
  lean) python3 single.py ;;
  nanoda|both) python3 single.py --nanoda ;;
esac
