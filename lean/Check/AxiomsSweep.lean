import TotallyRealH10
import EtaleNorm

/-!
# Full-environment axiom sweep

Run with `lake env lean Check/AxiomsSweep.lean` from `lean/`.

For every constant in the environment whose name starts with `TotallyRealH10.` or
`EtaleNorm.`, and for every constant declared in a module of this project
(`TotallyRealH10.*`, `EtaleNorm`, `NormBaseChange`, `LocalNorm`, `QuadraticComparison`),
`Lean.collectAxioms` is called. The command fails if any of them depends on an axiom other than
`propext`, `Classical.choice`, `Quot.sound` (so in particular on `sorryAx` or on
`Lean.ofReduceBool` / `Lean.trustCompiler`, which `native_decide` introduces).
-/

open Lean Elab Command

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def projectModule (m : Name) : Bool :=
  (`TotallyRealH10).isPrefixOf m || [`TotallyRealH10, `EtaleNorm, `NormBaseChange, `LocalNorm,
    `QuadraticComparison].contains m

run_cmd do
  let env ← getEnv
  let mut byName : Array Name := #[]
  let mut byModule : Array Name := #[]
  for (n, _) in env.constants.toList do
    if (`TotallyRealH10).isPrefixOf n || (`EtaleNorm).isPrefixOf n then
      byName := byName.push n
    if let some idx := env.getModuleIdxFor? n then
      if projectModule (env.header.moduleNames[idx.toNat]!) then
        byModule := byModule.push n
  let roots := (byName ++ byModule).toList.eraseDups
  let mut violations : Array (Name × Array Name) := #[]
  let mut used : NameSet := {}
  for n in roots do
    let axs ← liftCoreM <| Lean.collectAxioms n
    for a in axs do used := used.insert a
    let bad := axs.filter (fun a => !allowedAxioms.contains a)
    unless bad.isEmpty do violations := violations.push (n, bad)
  logInfo m!"axiom sweep: {byName.size} declarations named TotallyRealH10.* / EtaleNorm.*; \
    {byModule.size} declarations defined in project modules; {roots.length} distinct \
    declarations checked; axioms used: {used.toList}; violations: {violations.size}"
  unless violations.isEmpty do
    throwError m!"axiom sweep FAILED: {violations.toList}"
