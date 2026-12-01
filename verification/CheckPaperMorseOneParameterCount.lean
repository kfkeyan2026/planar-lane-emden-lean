import LeanChecker
import PaperMorseSharpSourceEnvelope
import PaperMorseMovingCoreTest
import PaperMorseOneModeZeroMass
import PaperMorseOneSourceWeak
import PaperMorseOneOuter
import PaperMorseOneDilationMass
import PaperMorsePhysicalCoreTest
import PaperMorseScaleRate
import PaperMorseMatchedSpectralIdentity
import PaperMorseDilationPairing
import PaperMorseDilationSide
import PaperMorseFiniteProfileJets
import PaperMorseMatchedDilationLimit
import PaperMorseCoreEventualMass
import PaperMorseCorePointwiseMass
import PaperMorseMatchedBoundaryDecay
import PaperMorseScalarCellError
import PaperMorseMatchedContinuous
import PaperMorseCorePerturbation
import PaperMorseActualDilationPairing
import PaperMorseActualDilationError
import PaperMorseActualNoDilation
import PaperMorseTranslationGramCount
import PaperMorseActualTranslationCount
import PaperMorseOneFamilyBlowup
import PaperMorseOneParameterCount
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperMorseSharpSourceEnvelope","PaperMorseMovingCoreTest","PaperMorseOneModeZeroMass","PaperMorseOneSourceWeak","PaperMorseOneOuter","PaperMorseOneDilationMass","PaperMorsePhysicalCoreTest","PaperMorseScaleRate","PaperMorseMatchedSpectralIdentity","PaperMorseDilationPairing","PaperMorseDilationSide","PaperMorseFiniteProfileJets","PaperMorseMatchedDilationLimit","PaperMorseCoreEventualMass","PaperMorseCorePointwiseMass","PaperMorseMatchedBoundaryDecay","PaperMorseScalarCellError","PaperMorseMatchedContinuous","PaperMorseCorePerturbation","PaperMorseActualDilationPairing","PaperMorseActualDilationError","PaperMorseActualNoDilation","PaperMorseTranslationGramCount","PaperMorseActualTranslationCount","PaperMorseOneFamilyBlowup","PaperMorseOneParameterCount"] : Array String) do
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
  for mod in (#["PaperMorseSharpSourceEnvelope","PaperMorseMovingCoreTest","PaperMorseOneModeZeroMass","PaperMorseOneSourceWeak","PaperMorseOneOuter","PaperMorseOneDilationMass","PaperMorsePhysicalCoreTest","PaperMorseScaleRate","PaperMorseMatchedSpectralIdentity","PaperMorseDilationPairing","PaperMorseDilationSide","PaperMorseFiniteProfileJets","PaperMorseMatchedDilationLimit","PaperMorseCoreEventualMass","PaperMorseCorePointwiseMass","PaperMorseMatchedBoundaryDecay","PaperMorseScalarCellError","PaperMorseMatchedContinuous","PaperMorseCorePerturbation","PaperMorseActualDilationPairing","PaperMorseActualDilationError","PaperMorseActualNoDilation","PaperMorseTranslationGramCount","PaperMorseActualTranslationCount","PaperMorseOneFamilyBlowup","PaperMorseOneParameterCount"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
