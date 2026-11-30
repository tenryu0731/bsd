import BSDTrackA
import BsdB
import BsdExp

/-!
# Axiom audit for the whole repository

Run from the repository root (after `lake build`):

    lake env lean tools/AxiomScan.lean

1. **Full scan.** Every declaration (theorems, definitions, instances, auxiliary lemmas) that
   lives in a module of `BSDTrackA` or `BsdB` must depend only on `propext`, `Classical.choice`,
   `Quot.sound`. `sorryAx`, `Lean.ofReduceBool` (`native_decide`), `Lean.trustCompiler` and any
   user-declared `axiom` make the file fail to elaborate.
   The experimental library `BsdExp` (folder `experimental/`) is scanned the same way.
2. **Targets.** Every name listed in `tools/axiom-targets.txt` (the published results) must exist
   and be a theorem of the main line (`BSDTrackA` / `BsdB`, never `BsdExp`); its axioms are
   printed. A renamed or deleted headline result therefore fails the check instead of silently
   disappearing.
3. **Isolation.** No module of `BSDTrackA` / `BsdB` may import a module of `BsdExp`.
4. **Experimental targets.** Every line `<name> [assumes: C₁, …]` of
   `tools/experimental-targets.txt` must name a theorem of `BsdExp` with standard axioms only, list
   at least one assumption, and each `Cᵢ` must be a `BsdExp.Conj.*` definition occurring in a
   hypothesis of the theorem (so the dependence on the conjecture is visible in the statement).

The axiom sets are those computed by Lean's `collectAxioms` (the same as `#print axioms`).
-/

open Lean Elab Command

namespace AxiomScan

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The main line: published results live here. -/
def mainRoots : List Name := [`BSDTrackA, `BsdB]

/-- The experimental zone: results that assume unproven conjectures (as hypotheses). -/
def expRoots : List Name := [`BsdExp]

/-- Everything that is scanned for axioms. -/
def roots : List Name := mainRoots ++ expRoots

def inRoots (rs : List Name) (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some idx => rs.any fun r => r.isPrefixOf (env.header.moduleNames[idx.toNat]!)
  | none => false

def inRepo (env : Environment) (c : Name) : Bool := inRoots mainRoots env c

def inExp (env : Environment) (c : Name) : Bool := inRoots expRoots env c

/-- Constants occurring in the hypotheses (the domains of the leading `∀`/`→` binders) of a type.
An assumption that only occurs in the conclusion is not an assumption. -/
partial def hypConsts : Expr → Array Name
  | .forallE _ d b _ => d.getUsedConstants ++ hypConsts b
  | .mdata _ e => hypConsts e
  | _ => #[]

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
      if inExp env c then
        errs := errs.push m!"  experimental result in the published list: {c}"
      else if !inRepo env c then
        errs := errs.push m!"  not from this repository: {c}"
      let axs ← collectAxioms c
      let extra := axs.filter fun a => !allowed.contains a
      unless extra.isEmpty do errs := errs.push m!"  {c}: {extra.toList}"
      out := out.push m!"  {c}: {axs.toList}"
  logInfo (m!"axiom targets ({n}):\n" ++ MessageData.joinSep out.toList "\n")
  unless errs.isEmpty do
    throwError (m!"axiom targets: {errs.size} problems:\n" ++ MessageData.joinSep errs.toList "\n")

elab "#isolation_check" : command => do
  let env ← getEnv
  let mut bad : Array MessageData := #[]
  let mut mods : Nat := 0
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless mainRoots.any fun r => r.isPrefixOf m do continue
    mods := mods + 1
    for imp in env.header.moduleData[i]!.imports do
      if expRoots.any fun r => r.isPrefixOf imp.module then
        bad := bad.push m!"  {m} imports {imp.module}"
  unless bad.isEmpty do
    throwError (m!"isolation: the main line imports the experimental zone:\n" ++
      MessageData.joinSep bad.toList "\n")
  logInfo m!"isolation: OK, no module of {mainRoots} ({mods} modules) imports {expRoots}"

elab "#experimental_targets " path:str : command => do
  let env ← getEnv
  let lines ← IO.FS.lines path.getString
  let mut n : Nat := 0
  let mut errs : Array MessageData := #[]
  let mut out : Array MessageData := #[]
  for raw in lines do
    let l := raw.trimAscii.toString
    if l.isEmpty || l.startsWith "#" then continue
    -- format: `<name> [assumes: C₁, C₂, ...]`
    let nm := (l.splitOn " ").head!
    let c := nm.toName
    n := n + 1
    let assumed : List Name :=
      match l.splitOn "[assumes:" with
      | _ :: rest :: _ =>
        (((rest.splitOn "]").head!).splitOn ",").filterMap fun a =>
          let t := a.trimAscii.toString
          if t.isEmpty then none else some t.toName
      | _ => []
    if assumed.isEmpty then
      errs := errs.push m!"  {c}: no `[assumes: …]` (a result without assumptions belongs in the main line)"
    match env.find? c with
    | none => errs := errs.push m!"  missing: {c}"
    | some ci =>
      unless ci matches .thmInfo _ do errs := errs.push m!"  not a theorem: {c}"
      unless inExp env c do errs := errs.push m!"  not from the experimental zone: {c}"
      let axs ← collectAxioms c
      let extra := axs.filter fun a => !allowed.contains a
      unless extra.isEmpty do errs := errs.push m!"  {c}: {extra.toList}"
      let used := hypConsts ci.type
      for a in assumed do
        unless (`BsdExp.Conj).isPrefixOf a && (env.find? a).isSome do
          errs := errs.push m!"  {c}: assumption {a} is not a BsdExp.Conj definition"
        unless used.contains a do
          errs := errs.push m!"  {c}: assumption {a} does not occur in its hypotheses"
      out := out.push m!"  {c}: assumes {assumed}, axioms {axs.toList}"
  logInfo (m!"experimental targets ({n}):\n" ++ MessageData.joinSep out.toList "\n")
  unless errs.isEmpty do
    throwError (m!"experimental targets: {errs.size} problems:\n" ++
      MessageData.joinSep errs.toList "\n")

end AxiomScan

#axiom_scan
#isolation_check
#axiom_targets "tools/axiom-targets.txt"
#experimental_targets "tools/experimental-targets.txt"
