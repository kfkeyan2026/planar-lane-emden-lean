import LeanChecker
import PaperReducedActualBackgroundGradientFamily
import PaperReducedBackgroundValueFamily
import PaperReducedActualBackgroundJointC1
import PaperReducedActualAmbientBackgroundFamily
import PaperReducedCorrectionGradientSource
import PaperReducedActualCorrectionGradientFamily
import PaperReducedActualCorrectionExteriorSupply
import PaperReducedActualCorrectionJointC1
import PaperReducedCorrectionGradientDerivative
import PaperReducedCorrectionMovingGradient
import PaperReducedAugmentedMovingGradient
import PaperReducedActualCorrectionMovingGradient
import PaperReducedOriginalAmbientCorrectionFamily
import PaperReducedActualCorrectionCircleValueBound
import PaperReducedOriginalAmbientCircleFamily
import PaperReducedOriginalForceFamilyC1
import PaperReducedActualCorrectedForceErrorIntegrated
import PaperReducedActualCorrectionForceC0
import PaperReducedOriginalStatement
import PaperUniqueReducedZeroCanonicalC1
import PaperUniqueReducedZeroNeighborhood
import PaperUniqueReducedZeroActualContinuity
import PaperUniqueReducedZeroOriginalFamily
import PaperUniqueReducedZeroFamilyAPI
import PaperUniqueReducedZeroActualSelection
import PaperUniqueReducedZeroOriginalStatement
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperReducedActualBackgroundGradientFamily","PaperReducedBackgroundValueFamily","PaperReducedActualBackgroundJointC1","PaperReducedActualAmbientBackgroundFamily","PaperReducedCorrectionGradientSource","PaperReducedActualCorrectionGradientFamily","PaperReducedActualCorrectionExteriorSupply","PaperReducedActualCorrectionJointC1","PaperReducedCorrectionGradientDerivative","PaperReducedCorrectionMovingGradient","PaperReducedAugmentedMovingGradient","PaperReducedActualCorrectionMovingGradient","PaperReducedOriginalAmbientCorrectionFamily","PaperReducedActualCorrectionCircleValueBound","PaperReducedOriginalAmbientCircleFamily","PaperReducedOriginalForceFamilyC1","PaperReducedActualCorrectedForceErrorIntegrated","PaperReducedActualCorrectionForceC0","PaperReducedOriginalStatement","PaperUniqueReducedZeroCanonicalC1","PaperUniqueReducedZeroNeighborhood","PaperUniqueReducedZeroActualContinuity","PaperUniqueReducedZeroOriginalFamily","PaperUniqueReducedZeroFamilyAPI","PaperUniqueReducedZeroActualSelection","PaperUniqueReducedZeroOriginalStatement"] : Array String) do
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
  for mod in (#["PaperReducedActualBackgroundGradientFamily","PaperReducedBackgroundValueFamily","PaperReducedActualBackgroundJointC1","PaperReducedActualAmbientBackgroundFamily","PaperReducedCorrectionGradientSource","PaperReducedActualCorrectionGradientFamily","PaperReducedActualCorrectionExteriorSupply","PaperReducedActualCorrectionJointC1","PaperReducedCorrectionGradientDerivative","PaperReducedCorrectionMovingGradient","PaperReducedAugmentedMovingGradient","PaperReducedActualCorrectionMovingGradient","PaperReducedOriginalAmbientCorrectionFamily","PaperReducedActualCorrectionCircleValueBound","PaperReducedOriginalAmbientCircleFamily","PaperReducedOriginalForceFamilyC1","PaperReducedActualCorrectedForceErrorIntegrated","PaperReducedActualCorrectionForceC0","PaperReducedOriginalStatement","PaperUniqueReducedZeroCanonicalC1","PaperUniqueReducedZeroNeighborhood","PaperUniqueReducedZeroActualContinuity","PaperUniqueReducedZeroOriginalFamily","PaperUniqueReducedZeroFamilyAPI","PaperUniqueReducedZeroActualSelection","PaperUniqueReducedZeroOriginalStatement"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
