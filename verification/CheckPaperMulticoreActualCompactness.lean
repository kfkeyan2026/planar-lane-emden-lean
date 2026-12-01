import LeanChecker
import PaperMulticorePeakDensity
import PaperMulticorePeakBounds
import PaperMulticoreEnergyData
import PaperMulticoreActualPeaks
import PaperMulticoreActualScale
import PaperMulticoreNormalizedComparison
import PaperMulticoreSmallPower
import PaperMulticoreNormalizedDefect
import PaperMulticoreUniformComparison
import PaperMulticoreActualComparison
import PaperMulticoreGrowingDomains
import PaperMulticoreActualHarnack
import PaperMulticoreLocalBounds
import PaperMulticoreActualCompactness
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperMulticorePeakDensity","PaperMulticorePeakBounds","PaperMulticoreEnergyData","PaperMulticoreActualPeaks","PaperMulticoreActualScale","PaperMulticoreNormalizedComparison","PaperMulticoreSmallPower","PaperMulticoreNormalizedDefect","PaperMulticoreUniformComparison","PaperMulticoreActualComparison","PaperMulticoreGrowingDomains","PaperMulticoreActualHarnack","PaperMulticoreLocalBounds","PaperMulticoreActualCompactness"] : Array String) do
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
  for mod in (#["PaperMulticorePeakDensity","PaperMulticorePeakBounds","PaperMulticoreEnergyData","PaperMulticoreActualPeaks","PaperMulticoreActualScale","PaperMulticoreNormalizedComparison","PaperMulticoreSmallPower","PaperMulticoreNormalizedDefect","PaperMulticoreUniformComparison","PaperMulticoreActualComparison","PaperMulticoreGrowingDomains","PaperMulticoreActualHarnack","PaperMulticoreLocalBounds","PaperMulticoreActualCompactness"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
