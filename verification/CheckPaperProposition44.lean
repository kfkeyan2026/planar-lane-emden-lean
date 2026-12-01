import LeanChecker
import PaperDirichletFamilyContinuity
import PaperProjectedCoefficientContinuity
import PaperSameBranchCoefficientContinuity
import PaperSameBranchWeightContinuity
import PaperCoupledH01Continuity
import PaperActualParameterOperator
import PaperDirichletHigherLpOperators
import PaperDirichletHigherLpStability
import PaperCoupledHigherLpContinuity
import PaperCoupledH2Continuity
import PaperCoupledLowerW2Continuity
import PaperAllSpacesOperatorContinuity
import PaperActualBackgroundFamily
import PaperActualCompleteInverseFamily
import PaperOriginalProjectedInverse
import PaperProposition44
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperDirichletFamilyContinuity","PaperProjectedCoefficientContinuity","PaperSameBranchCoefficientContinuity","PaperSameBranchWeightContinuity","PaperCoupledH01Continuity","PaperActualParameterOperator","PaperDirichletHigherLpOperators","PaperDirichletHigherLpStability","PaperCoupledHigherLpContinuity","PaperCoupledH2Continuity","PaperCoupledLowerW2Continuity","PaperAllSpacesOperatorContinuity","PaperActualBackgroundFamily","PaperActualCompleteInverseFamily","PaperOriginalProjectedInverse","PaperProposition44"] : Array String) do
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
  for mod in (#["PaperDirichletFamilyContinuity","PaperProjectedCoefficientContinuity","PaperSameBranchCoefficientContinuity","PaperSameBranchWeightContinuity","PaperCoupledH01Continuity","PaperActualParameterOperator","PaperDirichletHigherLpOperators","PaperDirichletHigherLpStability","PaperCoupledHigherLpContinuity","PaperCoupledH2Continuity","PaperCoupledLowerW2Continuity","PaperAllSpacesOperatorContinuity","PaperActualBackgroundFamily","PaperActualCompleteInverseFamily","PaperOriginalProjectedInverse","PaperProposition44"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
