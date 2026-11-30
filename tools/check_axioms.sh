#!/usr/bin/env bash
# Axiom audit. Run from the repository root after `lake build`:
#   bash tools/check_axioms.sh
# Fails (exit 1) if any declaration of BSDTrackA / BsdB depends on an axiom other than
# propext, Classical.choice, Quot.sound, or if a name in tools/axiom-targets.txt is missing.
# See tools/AxiomScan.lean.
set -euo pipefail
cd "$(dirname "$0")/.."
lake env lean tools/AxiomScan.lean
echo "check_axioms: OK"
