#!/usr/bin/env bash
# Run after 'lake exe cache get'. The paper-only tests use no Lean installation.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
    "") lake env python3 -B scripts/check_lean.py ;;
    --paper) bash scripts/check_rows.sh --paper ;;
    *) echo "Use bash verify.sh [--paper]" >&2; exit 2 ;;
esac
python3 -B scripts/separation.py
