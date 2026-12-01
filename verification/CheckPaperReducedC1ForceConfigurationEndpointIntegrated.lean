import LeanChecker
import PaperReducedMovingSpatialGradient
import PaperReducedPhysicalHarmonicMovingJet
import PaperReducedActualHarmonicMovingJet
import PaperReducedQuantitativeHarmonicMovingJet
import PaperReducedMatchedHarmonicMovingJet
import PaperReducedMatchedFarMovingJet
import PaperReducedProjectionOuterMovingJet
import PaperReducedCanonicalMatchingJetBounds
import PaperReducedCanonicalProjectionCircleJet
import PaperReducedCanonicalCoefficientMovingJet
import PaperReducedRegularGradientJointC1Integrated
import PaperReducedCanonicalGreenJointGradientIntegrated
import PaperReducedC1CanonicalStressDerivative
import PaperReducedCanonicalCircleGradientC1Integrated
import PaperReducedCanonicalCircleCoefficientBoundsIntegrated
import PaperReducedCanonicalIndividualCircleJetsIntegrated
import PaperReducedCanonicalCircleAllAnglesIntegrated
import PaperReducedCanonicalCircleMovingPairIntegrated
import PaperReducedCanonicalBackgroundCircleErrorIntegrated
import PaperReducedCanonicalBackgroundForceErrorIntegrated
import PaperReducedProjectionSpecIdentity
import PaperReducedActualBackgroundCurveErrorIntegrated
import PaperReducedCanonicalLeadingForceJetIntegrated
import PaperReducedActualBackgroundOperatorErrorIntegrated
import PaperReducedCanonicalStressDifferentialIntegrated
import PaperReducedCanonicalStressPointwiseIntegrated
import PaperReducedC1ActualForceDifferentialErrorIntegrated
import PaperReducedCanonicalLeadingForceBoundsIntegrated
import PaperReducedC1ForceConfigurationEndpointIntegrated
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperReducedMovingSpatialGradient","PaperReducedPhysicalHarmonicMovingJet","PaperReducedActualHarmonicMovingJet","PaperReducedQuantitativeHarmonicMovingJet","PaperReducedMatchedHarmonicMovingJet","PaperReducedMatchedFarMovingJet","PaperReducedProjectionOuterMovingJet","PaperReducedCanonicalMatchingJetBounds","PaperReducedCanonicalProjectionCircleJet","PaperReducedCanonicalCoefficientMovingJet","PaperReducedRegularGradientJointC1Integrated","PaperReducedCanonicalGreenJointGradientIntegrated","PaperReducedC1CanonicalStressDerivative","PaperReducedCanonicalCircleGradientC1Integrated","PaperReducedCanonicalCircleCoefficientBoundsIntegrated","PaperReducedCanonicalIndividualCircleJetsIntegrated","PaperReducedCanonicalCircleAllAnglesIntegrated","PaperReducedCanonicalCircleMovingPairIntegrated","PaperReducedCanonicalBackgroundCircleErrorIntegrated","PaperReducedCanonicalBackgroundForceErrorIntegrated","PaperReducedProjectionSpecIdentity","PaperReducedActualBackgroundCurveErrorIntegrated","PaperReducedCanonicalLeadingForceJetIntegrated","PaperReducedActualBackgroundOperatorErrorIntegrated","PaperReducedCanonicalStressDifferentialIntegrated","PaperReducedCanonicalStressPointwiseIntegrated","PaperReducedC1ActualForceDifferentialErrorIntegrated","PaperReducedCanonicalLeadingForceBoundsIntegrated","PaperReducedC1ForceConfigurationEndpointIntegrated"] : Array String) do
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
  for mod in (#["PaperReducedMovingSpatialGradient","PaperReducedPhysicalHarmonicMovingJet","PaperReducedActualHarmonicMovingJet","PaperReducedQuantitativeHarmonicMovingJet","PaperReducedMatchedHarmonicMovingJet","PaperReducedMatchedFarMovingJet","PaperReducedProjectionOuterMovingJet","PaperReducedCanonicalMatchingJetBounds","PaperReducedCanonicalProjectionCircleJet","PaperReducedCanonicalCoefficientMovingJet","PaperReducedRegularGradientJointC1Integrated","PaperReducedCanonicalGreenJointGradientIntegrated","PaperReducedC1CanonicalStressDerivative","PaperReducedCanonicalCircleGradientC1Integrated","PaperReducedCanonicalCircleCoefficientBoundsIntegrated","PaperReducedCanonicalIndividualCircleJetsIntegrated","PaperReducedCanonicalCircleAllAnglesIntegrated","PaperReducedCanonicalCircleMovingPairIntegrated","PaperReducedCanonicalBackgroundCircleErrorIntegrated","PaperReducedCanonicalBackgroundForceErrorIntegrated","PaperReducedProjectionSpecIdentity","PaperReducedActualBackgroundCurveErrorIntegrated","PaperReducedCanonicalLeadingForceJetIntegrated","PaperReducedActualBackgroundOperatorErrorIntegrated","PaperReducedCanonicalStressDifferentialIntegrated","PaperReducedCanonicalStressPointwiseIntegrated","PaperReducedC1ActualForceDifferentialErrorIntegrated","PaperReducedCanonicalLeadingForceBoundsIntegrated","PaperReducedC1ForceConfigurationEndpointIntegrated"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
