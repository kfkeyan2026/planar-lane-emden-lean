import LeanChecker
import PaperTubeModulationBackgroundGram
import PaperTubeModulationActualTestingL1
import PaperTubeModulationActualScaleRatios
import PaperTubeModulationActualScaledTestingBCF
import PaperTubeModulationScaledNeighborhood
import PaperTubeModulationInnerGradient
import PaperTubeModulationOuterGradient
import PaperTubeModulationGlobalGradient
import PaperTubeModulationBackgroundMoment
import PaperTubeModulationBackgroundParameterData
import PaperTubeModulationBackgroundBCF
import PaperTubeModulationBackgroundSupply
import PaperTubeModulationBackgroundClosedMoments
import PaperTubeModulationBackgroundMomentSupply
import PaperTubeModulationBackgroundScaledTesting
import PaperTubeModulationActualScaledScale
import PaperTubeModulationScaledBackgroundBCF
import PaperTubeModulationActualBackgroundLipschitz
import PaperTubeModulationLiteralMoments
import PaperTubeModulationActualZero
import PaperTubeModulationActualConclusion
import PaperTubeModulationOriginalFamily
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperTubeModulationBackgroundGram","PaperTubeModulationActualTestingL1","PaperTubeModulationActualScaleRatios","PaperTubeModulationActualScaledTestingBCF","PaperTubeModulationScaledNeighborhood","PaperTubeModulationInnerGradient","PaperTubeModulationOuterGradient","PaperTubeModulationGlobalGradient","PaperTubeModulationBackgroundMoment","PaperTubeModulationBackgroundParameterData","PaperTubeModulationBackgroundBCF","PaperTubeModulationBackgroundSupply","PaperTubeModulationBackgroundClosedMoments","PaperTubeModulationBackgroundMomentSupply","PaperTubeModulationBackgroundScaledTesting","PaperTubeModulationActualScaledScale","PaperTubeModulationScaledBackgroundBCF","PaperTubeModulationActualBackgroundLipschitz","PaperTubeModulationLiteralMoments","PaperTubeModulationActualZero","PaperTubeModulationActualConclusion","PaperTubeModulationOriginalFamily"] : Array String) do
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
  for mod in (#["PaperTubeModulationBackgroundGram","PaperTubeModulationActualTestingL1","PaperTubeModulationActualScaleRatios","PaperTubeModulationActualScaledTestingBCF","PaperTubeModulationScaledNeighborhood","PaperTubeModulationInnerGradient","PaperTubeModulationOuterGradient","PaperTubeModulationGlobalGradient","PaperTubeModulationBackgroundMoment","PaperTubeModulationBackgroundParameterData","PaperTubeModulationBackgroundBCF","PaperTubeModulationBackgroundSupply","PaperTubeModulationBackgroundClosedMoments","PaperTubeModulationBackgroundMomentSupply","PaperTubeModulationBackgroundScaledTesting","PaperTubeModulationActualScaledScale","PaperTubeModulationScaledBackgroundBCF","PaperTubeModulationActualBackgroundLipschitz","PaperTubeModulationLiteralMoments","PaperTubeModulationActualZero","PaperTubeModulationActualConclusion","PaperTubeModulationOriginalFamily"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
