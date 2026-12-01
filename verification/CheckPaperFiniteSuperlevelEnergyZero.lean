import LeanChecker
import PaperFiniteSuperlevelGreenMass
import PaperFiniteSuperlevelSourceBudget
import PaperFiniteSuperlevelCondition
import PaperFiniteSuperlevelEnergyRelative
import PaperFiniteSuperlevelPowerDecay
import PaperFiniteWeakOpenBound
import PaperFiniteSuperlevelMeasureSupport
import PaperFiniteSuperlevelNoSourceAtom
import PaperFiniteSuperlevelSourceCompactness
import PaperFiniteSuperlevelSourceZero
import PaperFiniteSuperlevelGreenLimit
import PaperFiniteSuperlevelEnergyZero
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperFiniteSuperlevelGreenMass","PaperFiniteSuperlevelSourceBudget","PaperFiniteSuperlevelCondition","PaperFiniteSuperlevelEnergyRelative","PaperFiniteSuperlevelPowerDecay","PaperFiniteWeakOpenBound","PaperFiniteSuperlevelMeasureSupport","PaperFiniteSuperlevelNoSourceAtom","PaperFiniteSuperlevelSourceCompactness","PaperFiniteSuperlevelSourceZero","PaperFiniteSuperlevelGreenLimit","PaperFiniteSuperlevelEnergyZero"] : Array String) do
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
  for mod in (#["PaperFiniteSuperlevelGreenMass","PaperFiniteSuperlevelSourceBudget","PaperFiniteSuperlevelCondition","PaperFiniteSuperlevelEnergyRelative","PaperFiniteSuperlevelPowerDecay","PaperFiniteWeakOpenBound","PaperFiniteSuperlevelMeasureSupport","PaperFiniteSuperlevelNoSourceAtom","PaperFiniteSuperlevelSourceCompactness","PaperFiniteSuperlevelSourceZero","PaperFiniteSuperlevelGreenLimit","PaperFiniteSuperlevelEnergyZero"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
