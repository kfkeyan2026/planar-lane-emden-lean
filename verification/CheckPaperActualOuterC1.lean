import LeanChecker
import PaperActualForcedRegularity
import PaperProjectedPotentialGap
import PaperProjectedPotentialConvergence
import PaperActualSourceEnvelope
import PaperActualRescaledPotential
import PaperActualRescaledSources
import PaperActualBubbleLimit
import PaperActualCommonBubbleLimit
import PaperActualCommonDilation
import PaperActualCoreSourceMass
import PaperActualFullCoreMass
import PaperActualOuterC1
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperActualForcedRegularity","PaperProjectedPotentialGap","PaperProjectedPotentialConvergence","PaperActualSourceEnvelope","PaperActualRescaledPotential","PaperActualRescaledSources","PaperActualBubbleLimit","PaperActualCommonBubbleLimit","PaperActualCommonDilation","PaperActualCoreSourceMass","PaperActualFullCoreMass","PaperActualOuterC1"] : Array String) do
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
  for mod in (#["PaperActualForcedRegularity","PaperProjectedPotentialGap","PaperProjectedPotentialConvergence","PaperActualSourceEnvelope","PaperActualRescaledPotential","PaperActualRescaledSources","PaperActualBubbleLimit","PaperActualCommonBubbleLimit","PaperActualCommonDilation","PaperActualCoreSourceMass","PaperActualFullCoreMass","PaperActualOuterC1"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
