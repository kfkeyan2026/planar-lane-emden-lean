import LeanChecker
import PaperIdentificationRegularGradient
import PaperIdentificationPotentialEnvelope
import PaperIdentificationTailEnvelope
import PaperIdentificationSmallCenterSource
import PaperIdentificationRegularIntegral
import PaperIdentificationFarPotential
import PaperIdentificationCenteredCutoff
import PaperIdentificationEntirePotential
import PaperIdentificationRadialPotential
import PaperIdentificationGreenDecomposition
import PaperIdentificationAnnularSource
import PaperIdentificationSourceMeasurability
import PaperIdentificationActualTail
import PaperIdentificationFarSource
import PaperIdentificationPhysicalError
import PaperIdentificationTruncatedPotential
import PaperIdentificationNormalizedCore
import PaperIdentificationSourcePotential
import PaperIdentificationIntegralExtension
import PaperIdentificationNormalizedCutoff
import PaperIdentificationCoreSource
import PaperIdentificationActualPhysical
import PaperIdentificationPowerPotential
import PaperIdentificationRadialIntegralSystem
import PaperIdentificationEventualInverse
import PaperIdentificationSubtractedEstimate
import PaperIdentificationActualIntegralSystem
import PaperIdentificationActualInverse
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperIdentificationRegularGradient","PaperIdentificationPotentialEnvelope","PaperIdentificationTailEnvelope","PaperIdentificationSmallCenterSource","PaperIdentificationRegularIntegral","PaperIdentificationFarPotential","PaperIdentificationCenteredCutoff","PaperIdentificationEntirePotential","PaperIdentificationRadialPotential","PaperIdentificationGreenDecomposition","PaperIdentificationAnnularSource","PaperIdentificationSourceMeasurability","PaperIdentificationActualTail","PaperIdentificationFarSource","PaperIdentificationPhysicalError","PaperIdentificationTruncatedPotential","PaperIdentificationNormalizedCore","PaperIdentificationSourcePotential","PaperIdentificationIntegralExtension","PaperIdentificationNormalizedCutoff","PaperIdentificationCoreSource","PaperIdentificationActualPhysical","PaperIdentificationPowerPotential","PaperIdentificationRadialIntegralSystem","PaperIdentificationEventualInverse","PaperIdentificationSubtractedEstimate","PaperIdentificationActualIntegralSystem","PaperIdentificationActualInverse"] : Array String) do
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
  for mod in (#["PaperIdentificationRegularGradient","PaperIdentificationPotentialEnvelope","PaperIdentificationTailEnvelope","PaperIdentificationSmallCenterSource","PaperIdentificationRegularIntegral","PaperIdentificationFarPotential","PaperIdentificationCenteredCutoff","PaperIdentificationEntirePotential","PaperIdentificationRadialPotential","PaperIdentificationGreenDecomposition","PaperIdentificationAnnularSource","PaperIdentificationSourceMeasurability","PaperIdentificationActualTail","PaperIdentificationFarSource","PaperIdentificationPhysicalError","PaperIdentificationTruncatedPotential","PaperIdentificationNormalizedCore","PaperIdentificationSourcePotential","PaperIdentificationIntegralExtension","PaperIdentificationNormalizedCutoff","PaperIdentificationCoreSource","PaperIdentificationActualPhysical","PaperIdentificationPowerPotential","PaperIdentificationRadialIntegralSystem","PaperIdentificationEventualInverse","PaperIdentificationSubtractedEstimate","PaperIdentificationActualIntegralSystem","PaperIdentificationActualInverse"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
