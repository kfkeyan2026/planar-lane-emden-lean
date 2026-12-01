import LeanChecker
import PaperNonlinearNormalizedErrorJets
import PaperNonlinearNormalizedBaseJets
import PaperNonlinearNormalizedErrorIdentity
import PaperNonlinearNormalizedErrorSmall
import PaperNonlinearActualIncrementW22
import PaperNonlinearNormalizedErrorSobolev
import PaperNonlinearNormalizedResidualW22
import PaperNonlinearResidualRescaleIdentity
import PaperNonlinearOtherBubbleSources
import PaperNonlinearOtherBubbleSobolev
import PaperNonlinearActualResidualW22
import PaperNonlinearMatchingScale
import PaperNonlinearRescaledMultiplierCutoffThree
import PaperNonlinearActualInnerSourceW22
import PaperNonlinearCorrectionSourceClassical
import PaperNonlinearActualInnerC2Holder
import PaperNonlinearActualInnerOrdinaryJets
import PaperNonlinearFamilySpatialCore
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperNonlinearNormalizedErrorJets","PaperNonlinearNormalizedBaseJets","PaperNonlinearNormalizedErrorIdentity","PaperNonlinearNormalizedErrorSmall","PaperNonlinearActualIncrementW22","PaperNonlinearNormalizedErrorSobolev","PaperNonlinearNormalizedResidualW22","PaperNonlinearResidualRescaleIdentity","PaperNonlinearOtherBubbleSources","PaperNonlinearOtherBubbleSobolev","PaperNonlinearActualResidualW22","PaperNonlinearMatchingScale","PaperNonlinearRescaledMultiplierCutoffThree","PaperNonlinearActualInnerSourceW22","PaperNonlinearCorrectionSourceClassical","PaperNonlinearActualInnerC2Holder","PaperNonlinearActualInnerOrdinaryJets","PaperNonlinearFamilySpatialCore"] : Array String) do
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
  for mod in (#["PaperNonlinearNormalizedErrorJets","PaperNonlinearNormalizedBaseJets","PaperNonlinearNormalizedErrorIdentity","PaperNonlinearNormalizedErrorSmall","PaperNonlinearActualIncrementW22","PaperNonlinearNormalizedErrorSobolev","PaperNonlinearNormalizedResidualW22","PaperNonlinearResidualRescaleIdentity","PaperNonlinearOtherBubbleSources","PaperNonlinearOtherBubbleSobolev","PaperNonlinearActualResidualW22","PaperNonlinearMatchingScale","PaperNonlinearRescaledMultiplierCutoffThree","PaperNonlinearActualInnerSourceW22","PaperNonlinearCorrectionSourceClassical","PaperNonlinearActualInnerC2Holder","PaperNonlinearActualInnerOrdinaryJets","PaperNonlinearFamilySpatialCore"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
