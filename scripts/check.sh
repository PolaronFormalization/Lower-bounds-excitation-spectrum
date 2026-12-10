#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"

python3 scripts/check_sources.py
# Each library root imports all of its source files, checked above.
lake build MathPhys Froehlich StrongCoupling ExcitationLowerBound
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true verification/Examples.lean
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true verification/Main.lean
mkdir -p .lake/verification
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true --run \
  verification/Axioms.lean .lake/verification/audit.json
