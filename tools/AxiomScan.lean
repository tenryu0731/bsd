import BSDTrackA
import BsdB

/-!
# Axiom audit for the whole repository

Run from the repository root (after `lake build`):

    lake env lean tools/AxiomScan.lean

1. **Full scan.** Every declaration (theorems, definitions, instances, auxiliary lemmas) that
   lives in a module of `BSDTrackA` or `BsdB` must depend only on `propext`, `Classical.choice`,
   `Quot.sound`. `sorryAx`, `Lean.ofReduceBool` (`native_decide`), `Lean.trustCompiler` and any
   user-declared `axiom` make the file fail to elaborate.
2. **Targets.** Every name listed in `tools/axiom-targets.txt` (the published results) must exist
   and be a theorem of the repository; its axioms are printed. A renamed or deleted headline
   result therefore fails the check instead of silently disappearing.

The axiom sets are those computed by Lean's `collectAxioms` (the same as `#print axioms`).
-/

open Lean Elab Command

namespace AxiomScan

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def roots : List Name := [`BSDTrackA, `BsdB]

def inRepo (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some idx => roots.any fun r => r.isPrefixOf (env.header.moduleNames[idx.toNat]!)
  | none => false

elab "#axiom_scan" : command => do
  let env ← getEnv
  let mut n : Nat := 0
  let mut mods : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless roots.any fun r => r.isPrefixOf m do continue
    mods := mods + 1
    for c in env.header.moduleData[i]!.constNames do
      n := n + 1
      let axs ← collectAxioms c
      let extra := axs.filter fun a => !allowed.contains a
      unless extra.isEmpty do bad := bad.push (c, extra)
  if n == 0 then throwError "axiom scan: no declarations found in {roots}"
  unless bad.isEmpty do
    let lines := bad.toList.map fun (c, a) => m!"  {c}: {a.toList}"
    throwError m!"axiom scan: {bad.size} of {n} declarations use non-standard axioms:\n" ++
      MessageData.joinSep lines "\n"
  logInfo m!"axiom scan: OK, {n} declarations in {mods} modules of {roots} use only {allowed}"

elab "#axiom_targets " path:str : command => do
  let env ← getEnv
  let lines ← IO.FS.lines path.getString
  let mut n : Nat := 0
  let mut errs : Array MessageData := #[]
  let mut out : Array MessageData := #[]
  for raw in lines do
    let l := raw.trimAscii.toString
    if l.isEmpty || l.startsWith "#" then continue
    -- format: `<name>` optionally followed by whitespace and a tag such as `[unconditional]`
    let nm := (l.splitOn " ").head!
    let c := nm.toName
    n := n + 1
    match env.find? c with
    | none => errs := errs.push m!"  missing: {c}"
    | some ci =>
      unless ci matches .thmInfo _ do errs := errs.push m!"  not a theorem: {c}"
      unless inRepo env c do errs := errs.push m!"  not from this repository: {c}"
      let axs ← collectAxioms c
      let extra := axs.filter fun a => !allowed.contains a
      unless extra.isEmpty do errs := errs.push m!"  {c}: {extra.toList}"
      out := out.push m!"  {c}: {axs.toList}"
  logInfo (m!"axiom targets ({n}):\n" ++ MessageData.joinSep out.toList "\n")
  unless errs.isEmpty do
    throwError (m!"axiom targets: {errs.size} problems:\n" ++ MessageData.joinSep errs.toList "\n")

end AxiomScan

#axiom_scan
#axiom_targets "tools/axiom-targets.txt"
