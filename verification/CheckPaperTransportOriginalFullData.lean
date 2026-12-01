import LeanChecker
import PaperTransportCanonicalCoreSource
import PaperTransportExteriorGreen
import PaperTransportActualExteriorLeading
import PaperTransportCanonicalExteriorLeading
import PaperTransportActualExteriorTail
import PaperTransportExteriorLeadingIdentity
import PaperTransportCanonicalProjectionGlobal
import PaperTransportActualExteriorPowers
import PaperTransportActualResidualIdentity
import PaperTransportActualGlobalAssembly
import PaperTransportCanonicalResidual
import PaperTransportFullResidualTransport
import PaperTransportActualTesting
import PaperTransportMatchedHarmonicJets
import PaperTransportCanonicalHarmonicJets
import PaperTransportOriginalDataClauses
import PaperTransportFullProjectionTransport
import PaperTransportProjectionSupply
import PaperTransportProjectionFamilySupply
import PaperTransportResidualDifferentiability
import PaperTransportQuantitativeHarmonicC1
import PaperTransportMatchedHarmonicC1
import PaperTransportCanonicalHarmonicC1
import PaperTransportOriginalFullData
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperTransportCanonicalCoreSource","PaperTransportExteriorGreen","PaperTransportActualExteriorLeading","PaperTransportCanonicalExteriorLeading","PaperTransportActualExteriorTail","PaperTransportExteriorLeadingIdentity","PaperTransportCanonicalProjectionGlobal","PaperTransportActualExteriorPowers","PaperTransportActualResidualIdentity","PaperTransportActualGlobalAssembly","PaperTransportCanonicalResidual","PaperTransportFullResidualTransport","PaperTransportActualTesting","PaperTransportMatchedHarmonicJets","PaperTransportCanonicalHarmonicJets","PaperTransportOriginalDataClauses","PaperTransportFullProjectionTransport","PaperTransportProjectionSupply","PaperTransportProjectionFamilySupply","PaperTransportResidualDifferentiability","PaperTransportQuantitativeHarmonicC1","PaperTransportMatchedHarmonicC1","PaperTransportCanonicalHarmonicC1","PaperTransportOriginalFullData"] : Array String) do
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
  for mod in (#["PaperTransportCanonicalCoreSource","PaperTransportExteriorGreen","PaperTransportActualExteriorLeading","PaperTransportCanonicalExteriorLeading","PaperTransportActualExteriorTail","PaperTransportExteriorLeadingIdentity","PaperTransportCanonicalProjectionGlobal","PaperTransportActualExteriorPowers","PaperTransportActualResidualIdentity","PaperTransportActualGlobalAssembly","PaperTransportCanonicalResidual","PaperTransportFullResidualTransport","PaperTransportActualTesting","PaperTransportMatchedHarmonicJets","PaperTransportCanonicalHarmonicJets","PaperTransportOriginalDataClauses","PaperTransportFullProjectionTransport","PaperTransportProjectionSupply","PaperTransportProjectionFamilySupply","PaperTransportResidualDifferentiability","PaperTransportQuantitativeHarmonicC1","PaperTransportMatchedHarmonicC1","PaperTransportCanonicalHarmonicC1","PaperTransportOriginalFullData"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
