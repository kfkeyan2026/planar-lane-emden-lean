import LeanChecker
import PaperActualReducedKernelEquiv
import PaperActualGeneralKernel
import PaperDirichletKernelRegularity
import PaperDirichletKernelIdentification
import PaperGeneralKernelOriginalFamily
import PaperPhysicalKernelIdentification
import PaperActualFullKernel
import PaperFullKernelOriginalFamily
import PaperKernelOriginalStatement
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperActualReducedKernelEquiv","PaperActualGeneralKernel","PaperDirichletKernelRegularity","PaperDirichletKernelIdentification","PaperGeneralKernelOriginalFamily","PaperPhysicalKernelIdentification","PaperActualFullKernel","PaperFullKernelOriginalFamily","PaperKernelOriginalStatement"] : Array String) do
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
  for mod in (#["PaperActualReducedKernelEquiv","PaperActualGeneralKernel","PaperDirichletKernelRegularity","PaperDirichletKernelIdentification","PaperGeneralKernelOriginalFamily","PaperPhysicalKernelIdentification","PaperActualFullKernel","PaperFullKernelOriginalFamily","PaperKernelOriginalStatement"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
