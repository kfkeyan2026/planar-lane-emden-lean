import LeanChecker
import PaperNonlinearClosedBackground
import PaperNonlinearActualInverseMap
import PaperNonlinearBackgroundContinuity
import PaperNonlinearSameBranchBackground
import PaperNonlinearActualFixedPoint
import PaperNonlinearFixedPointForcing
import PaperNonlinearCorrectedPoisson
import PaperNonlinearActualCorrection
import PaperNonlinearSameBranchFixedPoint
import PaperNonlinearClosedCorrectedPoisson
import PaperNonlinearClosedSolutionCorrection
import PaperActualReducedFamilyData
import PaperDirichletC1Stability
import PaperCoupledC1Continuity
import PaperNonlinearSameBranchC1FixedPoint
import PaperNonlinearSameBranchMultiplierFixedPoint
import PaperNonlinearActualFamily
import PaperActualReducedFamilySupply
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperNonlinearClosedBackground","PaperNonlinearActualInverseMap","PaperNonlinearBackgroundContinuity","PaperNonlinearSameBranchBackground","PaperNonlinearActualFixedPoint","PaperNonlinearFixedPointForcing","PaperNonlinearCorrectedPoisson","PaperNonlinearActualCorrection","PaperNonlinearSameBranchFixedPoint","PaperNonlinearClosedCorrectedPoisson","PaperNonlinearClosedSolutionCorrection","PaperActualReducedFamilyData","PaperDirichletC1Stability","PaperCoupledC1Continuity","PaperNonlinearSameBranchC1FixedPoint","PaperNonlinearSameBranchMultiplierFixedPoint","PaperNonlinearActualFamily","PaperActualReducedFamilySupply"] : Array String) do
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
  for mod in (#["PaperNonlinearClosedBackground","PaperNonlinearActualInverseMap","PaperNonlinearBackgroundContinuity","PaperNonlinearSameBranchBackground","PaperNonlinearActualFixedPoint","PaperNonlinearFixedPointForcing","PaperNonlinearCorrectedPoisson","PaperNonlinearActualCorrection","PaperNonlinearSameBranchFixedPoint","PaperNonlinearClosedCorrectedPoisson","PaperNonlinearClosedSolutionCorrection","PaperActualReducedFamilyData","PaperDirichletC1Stability","PaperCoupledC1Continuity","PaperNonlinearSameBranchC1FixedPoint","PaperNonlinearSameBranchMultiplierFixedPoint","PaperNonlinearActualFamily","PaperActualReducedFamilySupply"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
