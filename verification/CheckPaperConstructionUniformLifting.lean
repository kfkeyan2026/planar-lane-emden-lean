import LeanChecker
import PaperConstructionHarmonicLift
import PaperConstructionLiftingNorm
import PaperConstructionParameterDifferential
import PaperConstructionDifferentialNorm
import PaperConstructionLogDerivative
import PaperConstructionGreenLift
import PaperConstructionGreenData
import PaperConstructionDirichlet
import PaperConstructionHarmonicReplacement
import PaperConstructionLiftingRegularity
import PaperConstructionSourceHolder
import PaperConstructionGreenClassical
import PaperConstructionUniformLifting
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperConstructionHarmonicLift","PaperConstructionLiftingNorm","PaperConstructionParameterDifferential","PaperConstructionDifferentialNorm","PaperConstructionLogDerivative","PaperConstructionGreenLift","PaperConstructionGreenData","PaperConstructionDirichlet","PaperConstructionHarmonicReplacement","PaperConstructionLiftingRegularity","PaperConstructionSourceHolder","PaperConstructionGreenClassical","PaperConstructionUniformLifting"] : Array String) do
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
  for mod in (#["PaperConstructionHarmonicLift","PaperConstructionLiftingNorm","PaperConstructionParameterDifferential","PaperConstructionDifferentialNorm","PaperConstructionLogDerivative","PaperConstructionGreenLift","PaperConstructionGreenData","PaperConstructionDirichlet","PaperConstructionHarmonicReplacement","PaperConstructionLiftingRegularity","PaperConstructionSourceHolder","PaperConstructionGreenClassical","PaperConstructionUniformLifting"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
