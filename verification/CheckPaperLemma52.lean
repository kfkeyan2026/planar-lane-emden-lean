import LeanChecker
import PaperTransportFarFamilyRemainder
import PaperTransportCanonicalFarTailC1
import PaperTransportOriginalCompleteData
import PaperTransportCurveDataClauses
import PaperTransportOriginalFarDistance
import PaperTransportResidualCurveInvariance
import PaperTransportMatchedResidualCurve
import PaperTransportProjectionOperatorRegular
import PaperTransportHarmonicOperatorQuantitative
import PaperTransportHarmonicOperatorMatched
import PaperTransportProjectionOperatorMatched
import PaperTransportProjectionOperatorCanonical
import PaperTransportCanonicalResidualCurve
import PaperTransportOriginalCurveData
import PaperTransportClosedSubtractionJets
import PaperTransportClosedFarRemainder
import PaperTransportOriginalClosedFarData
import PaperLemma52
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperTransportFarFamilyRemainder","PaperTransportCanonicalFarTailC1","PaperTransportOriginalCompleteData","PaperTransportCurveDataClauses","PaperTransportOriginalFarDistance","PaperTransportResidualCurveInvariance","PaperTransportMatchedResidualCurve","PaperTransportProjectionOperatorRegular","PaperTransportHarmonicOperatorQuantitative","PaperTransportHarmonicOperatorMatched","PaperTransportProjectionOperatorMatched","PaperTransportProjectionOperatorCanonical","PaperTransportCanonicalResidualCurve","PaperTransportOriginalCurveData","PaperTransportClosedSubtractionJets","PaperTransportClosedFarRemainder","PaperTransportOriginalClosedFarData","PaperLemma52"] : Array String) do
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
  for mod in (#["PaperTransportFarFamilyRemainder","PaperTransportCanonicalFarTailC1","PaperTransportOriginalCompleteData","PaperTransportCurveDataClauses","PaperTransportOriginalFarDistance","PaperTransportResidualCurveInvariance","PaperTransportMatchedResidualCurve","PaperTransportProjectionOperatorRegular","PaperTransportHarmonicOperatorQuantitative","PaperTransportHarmonicOperatorMatched","PaperTransportProjectionOperatorMatched","PaperTransportProjectionOperatorCanonical","PaperTransportCanonicalResidualCurve","PaperTransportOriginalCurveData","PaperTransportClosedSubtractionJets","PaperTransportClosedFarRemainder","PaperTransportOriginalClosedFarData","PaperLemma52"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
