import ChanSolution

open Lean

set_option pp.proofs false
set_option pp.funBinderTypes true
set_option pp.fullNames true
set_option maxHeartbeats 0

#check Chan.solution
#print axioms Chan.solution
#check Chan.constant_positive
#print axioms Chan.constant_positive
#check Chan.native_variance_integrable
#print axioms Chan.native_variance_integrable
#check Chan.sinc_integrand_integrable
#print axioms Chan.sinc_integrand_integrable

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules : Array Name := #[
    `ChanDefs,
    `ChanNative,
    `ChanBlockOps,
    `ChanRatioIntegral,
    `ChanMaxCov,
    `ChanDiagKernel,
    `ChanDiagSieve,
    `ChanDiagFourier,
    `ChanFourierWeight,
    `ChanFourierSeries,
    `ChanSpacingSum,
    `ChanSpacingFreq,
    `ChanArithmetic,
    `ChanEnergy,
    `ChanBlockWindow,
    `ChanBlockProfile,
    `ChanRatioDiscrete,
    `ChanMaxBlock,
    `ChanDiagDensity,
    `ChanDiagGrid,
    `ChanDiagConstant,
    `ChanFourierApprox,
    `ChanSpacingPack,
    `ChanBands,
    `ChanDensity,
    `ChanContinuous,
    `ChanBlockRatio,
    `ChanRatio,
    `ChanMaxMass,
    `ChanDiagonal,
    `ChanFourierPairs,
    `ChanSpacing,
    `ChanBoxEstimate,
    `ChanWindow,
    `ChanBlock,
    `ChanMaxTree,
    `ChanFourier,
    `ChanChoice,
    `ChanMaximal,
    `ChanParameters,
    `ChanFold,
    `ChanConjecture,
    `ChanSolution]
  let mut found : NameSet := {}
  let mut count : Nat := 0
  let mut decls : Nat := 0
  let mut proofs : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless modules.contains mod do continue
    count := count + 1
    for info in data.constants do
      if let .axiomInfo _ := info then throwError "Postulate {info.name}"
      let deps ← collectAxioms info.name
      for ax in deps do
        unless allowed.contains ax do throwError "{info.name} uses {ax}"
        found := found.insert ax
      logInfo m!"Declaration {mod} {info.name} {deps}"
      decls := decls + 1
      if info.isTheorem then proofs := proofs + 1
    logInfo m!"Audited {mod} ({data.constants.size} declarations)"
  unless count == modules.size do throwError "Missing local modules"
  logInfo m!"{count} modules, {decls} declarations, {proofs} theorems"
  logInfo m!"Axiom union {found.toList}"
  for name in [``Chan.solution, ``Chan.constant_positive, ``Chan.native_variance_integrable, ``Chan.sinc_integrand_integrable] do
    let some (.thmInfo info) := env.find? name | throwError "Missing theorem {name}"
    unless info.levelParams.isEmpty do throwError "Universe parameters on {name}"
    let used := info.type.getUsedConstants
    for c in used do
      let some idx := env.getModuleIdxFor? c | throwError "Unknown constant {c}"
      let mod := env.header.moduleNames[idx.toNat]!
      unless #[`Init, `Lean, `Std, `Mathlib].any (·.isPrefixOf mod) do
        throwError "{name} mentions {c} from {mod} in its statement"
    logInfo m!"Native type {name} ({used.size} constants) {used.toList}"
