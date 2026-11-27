import BSDTrackA
/-! Run `lake env lean trackA/AxiomCheck.lean`. Every theorem must depend only on
`propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`, no extra axioms). -/
#check @BSDTrackA.mordellWeil_rat
#check @BSDTrackA.mordellWeil_numberField
#print axioms BSDTrackA.mordellWeil_rat
#print axioms BSDTrackA.mordellWeil_numberField
#print axioms BSDTrackA.NF.mordellWeil
#print axioms BSDTrackA.NF.finiteIndex_two
#print axioms BSDTrackA.NF.finite_sqClass
#print axioms BSDTrackA.mordellWeil
#print axioms BSDTrackA.finiteIndex_two
#print axioms BSDTrackA.ker_descentHom_le
#print axioms BSDTrackA.deltaPt_add
