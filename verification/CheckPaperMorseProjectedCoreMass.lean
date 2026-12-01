import LeanChecker
import PaperMorsePolynomialTesting
import PaperSphereStereoLift
import PaperMorseSphereEigenfunction
import PaperMorseLiouvilleSpectrum
import PaperMorseSpectralCoreCapture
import PaperMorseActualSpectralBarrier
import PaperMorseCommonSpectralBlowup
import PaperMorseScalarBarrierIdentity
import PaperMorseActualCommonSpectrum
import PaperMorseCoreMass
import PaperMorseSharpPotentialMass
import PaperMorseProjectedCoreMass
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperMorsePolynomialTesting","PaperSphereStereoLift","PaperMorseSphereEigenfunction","PaperMorseLiouvilleSpectrum","PaperMorseSpectralCoreCapture","PaperMorseActualSpectralBarrier","PaperMorseCommonSpectralBlowup","PaperMorseScalarBarrierIdentity","PaperMorseActualCommonSpectrum","PaperMorseCoreMass","PaperMorseSharpPotentialMass","PaperMorseProjectedCoreMass"] : Array String) do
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
  for mod in (#["PaperMorsePolynomialTesting","PaperSphereStereoLift","PaperMorseSphereEigenfunction","PaperMorseLiouvilleSpectrum","PaperMorseSpectralCoreCapture","PaperMorseActualSpectralBarrier","PaperMorseCommonSpectralBlowup","PaperMorseScalarBarrierIdentity","PaperMorseActualCommonSpectrum","PaperMorseCoreMass","PaperMorseSharpPotentialMass","PaperMorseProjectedCoreMass"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
