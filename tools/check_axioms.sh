#!/usr/bin/env bash
# Axiom audit. Run from the repository root after `lake build`:
#   bash tools/check_axioms.sh
# Fails (exit 1) if any declaration of BSDTrackA / BsdB / BsdExp depends on an axiom other than
# propext, Classical.choice, Quot.sound, if the main line imports BsdExp, or if a name in
# tools/axiom-targets.txt or tools/experimental-targets.txt fails its check.
# See tools/AxiomScan.lean.
set -euo pipefail
cd "$(dirname "$0")/.."
lake env lean tools/AxiomScan.lean
echo "check_axioms: OK"
