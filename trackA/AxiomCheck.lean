import BSDTrackA
/-! Run `lake env lean trackA/AxiomCheck.lean`. Every theorem must depend only on
`propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`, no extra axioms). -/
#print axioms BSDTrackA.mordellWeil
#print axioms BSDTrackA.mordellWeil_ofRoots
#print axioms BSDTrackA.finiteIndex_two
#print axioms BSDTrackA.ker_descentHom_le
#print axioms BSDTrackA.deltaPt_add
