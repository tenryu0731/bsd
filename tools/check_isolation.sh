#!/usr/bin/env bash
# Isolation of the experimental zone (experimental/, library BsdExp).
#   bash tools/check_isolation.sh
# Fails (exit 1) if a Lean file of the main line (trackA/, trackB/) imports BsdExp, or if a file of
# experimental/ declares an `axiom`. tools/AxiomScan.lean re-checks the import graph after the build.
set -euo pipefail
cd "$(dirname "$0")/.."
fail=0
if grep -rnE --include='*.lean' '^[[:space:]]*import[[:space:]]+BsdExp' trackA trackB; then
  echo "check_isolation: the main line (trackA/, trackB/) must not import the experimental zone (BsdExp)"
  fail=1
fi
if grep -rnE --include='*.lean' '^[[:space:]]*((private|protected|noncomputable|unsafe)[[:space:]]+)*axiom[[:space:]]' experimental; then
  echo "check_isolation: experimental/ must state conjectures as hypotheses (def … : Prop), not as axiom"
  fail=1
fi
[ "$fail" -eq 0 ] || exit 1
echo "check_isolation: OK"
