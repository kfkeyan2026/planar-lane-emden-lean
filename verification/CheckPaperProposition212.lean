import LeanChecker
import PaperC2GaussCharts
import PaperC2GaussAtlas
import PaperC2GaussFunctional
import PaperConformalStress
import PaperClosedConformalStress
import PaperConformalPohozaev
import PaperSourceCompactCore
import PaperGreenStrictPositive
import PaperGreenCompactLower
import PaperSourceInteriorLower
import PaperLocalLogHopf
import PaperTangentBallHopf
import PaperGraphNormalTrace
import PaperGraphNormalSign
import PaperUniformSourceNormalLower
import PaperGraphSourceNormalLower
import PaperGraphFluxMonotonicity
import PaperBoundaryStressLower
import PaperConformalEnergyWithField
import PaperProposition212
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperC2GaussCharts","PaperC2GaussAtlas","PaperC2GaussFunctional","PaperConformalStress","PaperClosedConformalStress","PaperConformalPohozaev","PaperSourceCompactCore","PaperGreenStrictPositive","PaperGreenCompactLower","PaperSourceInteriorLower","PaperLocalLogHopf","PaperTangentBallHopf","PaperGraphNormalTrace","PaperGraphNormalSign","PaperUniformSourceNormalLower","PaperGraphSourceNormalLower","PaperGraphFluxMonotonicity","PaperBoundaryStressLower","PaperConformalEnergyWithField","PaperProposition212"] : Array String) do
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
  for mod in (#["PaperC2GaussCharts","PaperC2GaussAtlas","PaperC2GaussFunctional","PaperConformalStress","PaperClosedConformalStress","PaperConformalPohozaev","PaperSourceCompactCore","PaperGreenStrictPositive","PaperGreenCompactLower","PaperSourceInteriorLower","PaperLocalLogHopf","PaperTangentBallHopf","PaperGraphNormalTrace","PaperGraphNormalSign","PaperUniformSourceNormalLower","PaperGraphSourceNormalLower","PaperGraphFluxMonotonicity","PaperBoundaryStressLower","PaperConformalEnergyWithField","PaperProposition212"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
