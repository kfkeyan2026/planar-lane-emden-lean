import LeanChecker
import PaperCentersActualRate
import PaperCentersActualDegreeExistence
import PaperCentersActualFamilyExistence
import PaperCentersZeroMultiplierPDE
import PaperCentersActualCenterValue
import PaperCentersActualPositivePDE
import PaperCentersActualScaleAmplitude
import PaperCentersNormalizedBackgroundValue
import PaperCentersNormalizedBackgroundC2
import PaperCentersNormalizedCorrectionC2
import PaperCentersActualInnerProfile
import PaperCentersSelectedInnerScale
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperCentersActualRate","PaperCentersActualDegreeExistence","PaperCentersActualFamilyExistence","PaperCentersZeroMultiplierPDE","PaperCentersActualCenterValue","PaperCentersActualPositivePDE","PaperCentersActualScaleAmplitude","PaperCentersNormalizedBackgroundValue","PaperCentersNormalizedBackgroundC2","PaperCentersNormalizedCorrectionC2","PaperCentersActualInnerProfile","PaperCentersSelectedInnerScale"] : Array String) do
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
  for mod in (#["PaperCentersActualRate","PaperCentersActualDegreeExistence","PaperCentersActualFamilyExistence","PaperCentersZeroMultiplierPDE","PaperCentersActualCenterValue","PaperCentersActualPositivePDE","PaperCentersActualScaleAmplitude","PaperCentersNormalizedBackgroundValue","PaperCentersNormalizedBackgroundC2","PaperCentersNormalizedCorrectionC2","PaperCentersActualInnerProfile","PaperCentersSelectedInnerScale"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
