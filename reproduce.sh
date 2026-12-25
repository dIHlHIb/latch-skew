#!/bin/sh
# All computational steps run in sequence, without downloads.
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -f "$work/compare" "$work/rows"; rmdir "$work"' EXIT
"${CXX:-c++}" -std=c++17 -Wall -Wextra -O2 -ftrapv faces.cpp -o "$work/compare"
"$work/compare"
"$work/compare" grid > "$work/rows"
python3 -B tabulate.py "$work/rows"
