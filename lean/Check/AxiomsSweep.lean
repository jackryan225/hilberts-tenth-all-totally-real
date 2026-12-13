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

The sweep also fails if one of the Wave 5 / Wave 6 / `AllFields_*` modules of the December 2026
glue-elimination wave (`requiredModules`) is missing from the environment, so that a dropped
import in `TotallyRealH10.lean` cannot make the audit pass vacuously. It reports how many
declarations of those modules were checked.
-/

open Lean Elab Command

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def projectModule (m : Name) : Bool :=
  (`TotallyRealH10).isPrefixOf m || [`TotallyRealH10, `EtaleNorm, `NormBaseChange, `LocalNorm,
    `QuadraticComparison].contains m

/-- The modules added by the glue-elimination wave; each must be in the environment. -/
def requiredModules : List Name := [
  `TotallyRealH10.Wave5_MahlerDegreeFour,
  `TotallyRealH10.Wave5_CMRankOneElimination,
  `TotallyRealH10.Wave5_SelmerAndFrobenius,
  `TotallyRealH10.Wave5_TubeGateElimination,
  `TotallyRealH10.Wave5_RecognitionElimination,
  `TotallyRealH10.Wave6_CarrierProp22Fix,
  `TotallyRealH10.Wave6_GenuineHeightTubeAndTest,
  `TotallyRealH10.Wave6_RecognitionDischarge,
  `TotallyRealH10.Wave6_FinalIntegration,
  `TotallyRealH10.AllFields_UniformSubrings,
  `TotallyRealH10.AllFields_Sec3_ABCOddContact]

run_cmd do
  let env ← getEnv
  let missing := requiredModules.filter (fun m => !env.header.moduleNames.contains m)
  unless missing.isEmpty do
    throwError m!"axiom sweep FAILED: modules not imported: {missing}"
  let projectModules := env.header.moduleNames.filter projectModule
  let mut waveDecls : Nat := 0
  let mut byName : Array Name := #[]
  let mut byModule : Array Name := #[]
  for (n, _) in env.constants.toList do
    if (`TotallyRealH10).isPrefixOf n || (`EtaleNorm).isPrefixOf n then
      byName := byName.push n
    if let some idx := env.getModuleIdxFor? n then
      if projectModule (env.header.moduleNames[idx.toNat]!) then
        byModule := byModule.push n
      if requiredModules.contains (env.header.moduleNames[idx.toNat]!) then
        waveDecls := waveDecls + 1
  let roots := (byName ++ byModule).toList.eraseDups
  let mut violations : Array (Name × Array Name) := #[]
  let mut used : NameSet := {}
  for n in roots do
    let axs ← liftCoreM <| Lean.collectAxioms n
    for a in axs do used := used.insert a
    let bad := axs.filter (fun a => !allowedAxioms.contains a)
    unless bad.isEmpty do violations := violations.push (n, bad)
  logInfo m!"axiom sweep: {projectModules.size} project modules; {byName.size} declarations \
    named TotallyRealH10.* / EtaleNorm.*; {byModule.size} declarations defined in project \
    modules ({waveDecls} of them in the {requiredModules.length} Wave 5 / Wave 6 / AllFields \
    modules); {roots.length} distinct declarations checked; axioms used: {used.toList}; \
    violations: {violations.size}"
  unless violations.isEmpty do
    throwError m!"axiom sweep FAILED: {violations.toList}"
