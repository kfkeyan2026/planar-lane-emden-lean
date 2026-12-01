import LeanChecker
import PaperMainPropertiesJointCircle
import PaperMainPropertiesJointRefined
import PaperMainPropertiesJointFamily
import PaperMainPropertiesJointZeros
import PaperMainPropertiesJointSelection
import PaperMainPropertiesJointChosen
import PaperMainPropertiesChosenPolynomial
import PaperMainPropertiesChosenPeaks
import PaperMainPropertiesLocationRates
import PaperMainPropertiesOrderedPeaks
import PaperMainPropertiesReducedFamily
import PaperMainPropertiesSharedConstruction
import PaperMainPropertiesFixedPeaks
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperMainPropertiesJointCircle","PaperMainPropertiesJointRefined","PaperMainPropertiesJointFamily","PaperMainPropertiesJointZeros","PaperMainPropertiesJointSelection","PaperMainPropertiesJointChosen","PaperMainPropertiesChosenPolynomial","PaperMainPropertiesChosenPeaks","PaperMainPropertiesLocationRates","PaperMainPropertiesOrderedPeaks","PaperMainPropertiesReducedFamily","PaperMainPropertiesSharedConstruction","PaperMainPropertiesFixedPeaks"] : Array String) do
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
  for mod in (#["PaperMainPropertiesJointCircle","PaperMainPropertiesJointRefined","PaperMainPropertiesJointFamily","PaperMainPropertiesJointZeros","PaperMainPropertiesJointSelection","PaperMainPropertiesJointChosen","PaperMainPropertiesChosenPolynomial","PaperMainPropertiesChosenPeaks","PaperMainPropertiesLocationRates","PaperMainPropertiesOrderedPeaks","PaperMainPropertiesReducedFamily","PaperMainPropertiesSharedConstruction","PaperMainPropertiesFixedPeaks"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
