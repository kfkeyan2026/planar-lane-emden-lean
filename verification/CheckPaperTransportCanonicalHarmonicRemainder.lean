import LeanChecker
import PaperTransportCanonicalCutoffBound
import PaperTransportGreenRegularTransport
import PaperTransportGreenKernelCurves
import PaperTransportGeometricCurveSum
import PaperTransportActualErrorCurves
import PaperTransportCanonicalErrorBound
import PaperTransportActualFarTailIdentity
import PaperTransportCanonicalPhysicalTail
import PaperTransportActualLocalRemainder
import PaperTransportMatchedProjectionCore
import PaperTransportCanonicalProjectionCore
import PaperTransportCanonicalFarSource
import PaperTransportWeakC2Lifting
import PaperTransportC2HarmonicReplacement
import PaperTransportHarmonicC1Parameter
import PaperTransportLocalHarmonicParameter
import PaperTransportHarmonicTraceLifting
import PaperTransportHarmonicUniformTaylor
import PaperTransportHarmonicMovingEvaluation
import PaperTransportMovingHarmonicParameter
import PaperTransportPhysicalHarmonicParameter
import PaperTransportActualHarmonicTailParameter
import PaperTransportQuantitativeHarmonicTransport
import PaperTransportMatchedHarmonicRemainder
import PaperTransportCanonicalHarmonicRemainder
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperTransportCanonicalCutoffBound","PaperTransportGreenRegularTransport","PaperTransportGreenKernelCurves","PaperTransportGeometricCurveSum","PaperTransportActualErrorCurves","PaperTransportCanonicalErrorBound","PaperTransportActualFarTailIdentity","PaperTransportCanonicalPhysicalTail","PaperTransportActualLocalRemainder","PaperTransportMatchedProjectionCore","PaperTransportCanonicalProjectionCore","PaperTransportCanonicalFarSource","PaperTransportWeakC2Lifting","PaperTransportC2HarmonicReplacement","PaperTransportHarmonicC1Parameter","PaperTransportLocalHarmonicParameter","PaperTransportHarmonicTraceLifting","PaperTransportHarmonicUniformTaylor","PaperTransportHarmonicMovingEvaluation","PaperTransportMovingHarmonicParameter","PaperTransportPhysicalHarmonicParameter","PaperTransportActualHarmonicTailParameter","PaperTransportQuantitativeHarmonicTransport","PaperTransportMatchedHarmonicRemainder","PaperTransportCanonicalHarmonicRemainder"] : Array String) do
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
  for mod in (#["PaperTransportCanonicalCutoffBound","PaperTransportGreenRegularTransport","PaperTransportGreenKernelCurves","PaperTransportGeometricCurveSum","PaperTransportActualErrorCurves","PaperTransportCanonicalErrorBound","PaperTransportActualFarTailIdentity","PaperTransportCanonicalPhysicalTail","PaperTransportActualLocalRemainder","PaperTransportMatchedProjectionCore","PaperTransportCanonicalProjectionCore","PaperTransportCanonicalFarSource","PaperTransportWeakC2Lifting","PaperTransportC2HarmonicReplacement","PaperTransportHarmonicC1Parameter","PaperTransportLocalHarmonicParameter","PaperTransportHarmonicTraceLifting","PaperTransportHarmonicUniformTaylor","PaperTransportHarmonicMovingEvaluation","PaperTransportMovingHarmonicParameter","PaperTransportPhysicalHarmonicParameter","PaperTransportActualHarmonicTailParameter","PaperTransportQuantitativeHarmonicTransport","PaperTransportMatchedHarmonicRemainder","PaperTransportCanonicalHarmonicRemainder"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
