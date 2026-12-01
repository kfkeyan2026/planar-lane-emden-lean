import LeanChecker
import PaperRefinedExactBackgroundCircleError
import PaperRefinedExactBackgroundForceError
import PaperRefinedActualBackgroundCurveError
import PaperRefinedWeightedGreenPole
import PaperRefinedWeightedCircleJet
import PaperRefinedMatchingDifferences
import PaperRefinedCanonicalMatchingError
import PaperRefinedActualMassRatios
import PaperRefinedCanonicalAmplitudeRatios
import PaperRefinedActualCoefficientExpansion
import PaperRefinedExactCoefficientRegularity
import PaperRefinedActualWeightedCircleJet
import PaperRefinedActualBackgroundOperatorError
import PaperRefinedActualCorrectedForceError
import PaperRefinedOriginalCircleFamily
import PaperRefinedActualCoefficientFirstJet
import PaperRefinedWeightedCircleBounds
import PaperRefinedActualWeightedForceComparison
import PaperRefinedActualNormalization
import PaperRefinedWeightedGreenStress
import PaperRefinedWeightedGreenC1
import PaperRefinedActualWeightedGreenStress
import PaperRefinedNormalizedConfigurationEndpoint
import PaperRefinedInteractionKernels
import PaperRefinedActualWeightedExpansion
import PaperRefinedOriginalStatement
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperRefinedExactBackgroundCircleError","PaperRefinedExactBackgroundForceError","PaperRefinedActualBackgroundCurveError","PaperRefinedWeightedGreenPole","PaperRefinedWeightedCircleJet","PaperRefinedMatchingDifferences","PaperRefinedCanonicalMatchingError","PaperRefinedActualMassRatios","PaperRefinedCanonicalAmplitudeRatios","PaperRefinedActualCoefficientExpansion","PaperRefinedExactCoefficientRegularity","PaperRefinedActualWeightedCircleJet","PaperRefinedActualBackgroundOperatorError","PaperRefinedActualCorrectedForceError","PaperRefinedOriginalCircleFamily","PaperRefinedActualCoefficientFirstJet","PaperRefinedWeightedCircleBounds","PaperRefinedActualWeightedForceComparison","PaperRefinedActualNormalization","PaperRefinedWeightedGreenStress","PaperRefinedWeightedGreenC1","PaperRefinedActualWeightedGreenStress","PaperRefinedNormalizedConfigurationEndpoint","PaperRefinedInteractionKernels","PaperRefinedActualWeightedExpansion","PaperRefinedOriginalStatement"] : Array String) do
    let some idx := env.getModuleIdx? mod.toName | throwError "no such module: {mod}"
    let mut count : Nat := 0
    for info in env.header.moduleData[idx.toNat]!.constants do
      unless info.isTheorem || info.isDefinition do continue
      let ax ← collectAxioms info.name
      unless ax.all allow.contains do throwError "{info.name}: {ax}"
      count := count+1
    unless count>0 do throwError "no declarations"
    logInfo m!"AXIOMS_OK {mod} declarations={count}"

unsafe def kernelForPaper : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  for mod in (#["PaperRefinedExactBackgroundCircleError","PaperRefinedExactBackgroundForceError","PaperRefinedActualBackgroundCurveError","PaperRefinedWeightedGreenPole","PaperRefinedWeightedCircleJet","PaperRefinedMatchingDifferences","PaperRefinedCanonicalMatchingError","PaperRefinedActualMassRatios","PaperRefinedCanonicalAmplitudeRatios","PaperRefinedActualCoefficientExpansion","PaperRefinedExactCoefficientRegularity","PaperRefinedActualWeightedCircleJet","PaperRefinedActualBackgroundOperatorError","PaperRefinedActualCorrectedForceError","PaperRefinedOriginalCircleFamily","PaperRefinedActualCoefficientFirstJet","PaperRefinedWeightedCircleBounds","PaperRefinedActualWeightedForceComparison","PaperRefinedActualNormalization","PaperRefinedWeightedGreenStress","PaperRefinedWeightedGreenC1","PaperRefinedActualWeightedGreenStress","PaperRefinedNormalizedConfigurationEndpoint","PaperRefinedInteractionKernels","PaperRefinedActualWeightedExpansion","PaperRefinedOriginalStatement"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
