#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export MATHLIB_NO_CACHE_ON_UPDATE=1
python3 -I -B audit.py --integrity
python3 -I -B verify_numbers.py
python3 -I -B check_prior.py
lake build
lake --no-build build
lake env lean --version
lake env python3 -I -B audit.py
lake env leanchecker -v Window
echo "PASS: Lean build, literal types, axioms, kernel replay and numerical checks."
