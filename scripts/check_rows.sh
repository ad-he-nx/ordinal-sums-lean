#!/usr/bin/env bash
# Run inside the Lean environment, or use --paper for the standalone arithmetic checks.
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1:-}" in
    "") compare=1 ;;
    --paper) compare=0 ;;
    *) echo "Use check_rows.sh [--paper]" >&2; exit 2 ;;
esac
for gen in prefixes tails cap_paths weights; do
    python3 -B "scripts/$gen.py" data/scores.txt --check
    echo "$gen matches"
done
mkdir -p .lake
work="$(mktemp -d .lake/rows.XXXXXXXX)"
trap 'rm -rf -- "$work"' EXIT
g++ -std=c++17 -O3 -Wall -Wextra -fopenmp -fsanitize=undefined \
    -fno-sanitize-recover=all checks/score_rows.cpp -o "$work/check"
python3 -B scripts/integer_rows.py > "$work/data"
python3 -B scripts/verify.py "$work/data"
if [ "$compare" -eq 1 ]; then
    lean -s 131072 --run ExportRows.lean > "$work/lean"
    cmp "$work/lean" "$work/data"
    echo "Lean and Python produced identical rows."
fi
OMP_NUM_THREADS="${JOBS:-2}" "$work/check" < "$work/data"
