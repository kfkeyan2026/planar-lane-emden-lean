import LeanChecker
import PaperIdentificationFiniteEnumeration
import PaperIdentificationPerturbedInverse
import PaperIdentificationEnumeratedSystem
import PaperIdentificationMatchingInverse
import PaperIdentificationFiniteVectorBounds
import PaperIdentificationMatchingDistance
import PaperIdentificationEnumeratedBounds
import PaperIdentificationBackgroundState
import PaperIdentificationActualBackgroundDistance
import PaperIdentificationNegativeLog
import PaperIdentificationScaledGreenNorm
import PaperIdentificationGreenAffine
import PaperIdentificationProjectionContraction
import PaperIdentificationActualCells
import PaperIdentificationPhysicalSourceError
import PaperIdentificationGreenSourceAlgebra
import PaperIdentificationCoreProjectionBound
import PaperIdentificationActualProjectionError
import PaperIdentificationBackgroundGreen
import PaperIdentificationUniformExpSum
import PaperIdentificationCoreAssembly
import PaperIdentificationFiniteProjectionAssembly
import PaperIdentificationProjectionSumError
import PaperIdentificationProjectedStateLipschitz
import PaperIdentificationBackgroundProjectionDistance
import PaperIdentificationBackgroundSequenceDistance
import PaperIdentificationClosedBackgroundDistance
import PaperIdentificationParameterMargins
import PaperIdentificationPolynomialTube
import PaperIdentificationTubeTransfer
import PaperIdentificationQuantizedFamily
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperIdentificationFiniteEnumeration","PaperIdentificationPerturbedInverse","PaperIdentificationEnumeratedSystem","PaperIdentificationMatchingInverse","PaperIdentificationFiniteVectorBounds","PaperIdentificationMatchingDistance","PaperIdentificationEnumeratedBounds","PaperIdentificationBackgroundState","PaperIdentificationActualBackgroundDistance","PaperIdentificationNegativeLog","PaperIdentificationScaledGreenNorm","PaperIdentificationGreenAffine","PaperIdentificationProjectionContraction","PaperIdentificationActualCells","PaperIdentificationPhysicalSourceError","PaperIdentificationGreenSourceAlgebra","PaperIdentificationCoreProjectionBound","PaperIdentificationActualProjectionError","PaperIdentificationBackgroundGreen","PaperIdentificationUniformExpSum","PaperIdentificationCoreAssembly","PaperIdentificationFiniteProjectionAssembly","PaperIdentificationProjectionSumError","PaperIdentificationProjectedStateLipschitz","PaperIdentificationBackgroundProjectionDistance","PaperIdentificationBackgroundSequenceDistance","PaperIdentificationClosedBackgroundDistance","PaperIdentificationParameterMargins","PaperIdentificationPolynomialTube","PaperIdentificationTubeTransfer","PaperIdentificationQuantizedFamily"] : Array String) do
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
  for mod in (#["PaperIdentificationFiniteEnumeration","PaperIdentificationPerturbedInverse","PaperIdentificationEnumeratedSystem","PaperIdentificationMatchingInverse","PaperIdentificationFiniteVectorBounds","PaperIdentificationMatchingDistance","PaperIdentificationEnumeratedBounds","PaperIdentificationBackgroundState","PaperIdentificationActualBackgroundDistance","PaperIdentificationNegativeLog","PaperIdentificationScaledGreenNorm","PaperIdentificationGreenAffine","PaperIdentificationProjectionContraction","PaperIdentificationActualCells","PaperIdentificationPhysicalSourceError","PaperIdentificationGreenSourceAlgebra","PaperIdentificationCoreProjectionBound","PaperIdentificationActualProjectionError","PaperIdentificationBackgroundGreen","PaperIdentificationUniformExpSum","PaperIdentificationCoreAssembly","PaperIdentificationFiniteProjectionAssembly","PaperIdentificationProjectionSumError","PaperIdentificationProjectedStateLipschitz","PaperIdentificationBackgroundProjectionDistance","PaperIdentificationBackgroundSequenceDistance","PaperIdentificationClosedBackgroundDistance","PaperIdentificationParameterMargins","PaperIdentificationPolynomialTube","PaperIdentificationTubeTransfer","PaperIdentificationQuantizedFamily"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
