import LeanChecker
import PaperC2HolderLocalizedSource
import PaperC2HolderActualSource
import PaperC2HolderOriginalGraph
import PaperC2HolderInverseJet
import PaperC2HolderInverseChart
import PaperC2HolderExponent
import PaperC2HolderBoundaryPatch
import PaperC2HolderGlobal
import PaperHolderDistributionRegularity
import PaperC2HolderGreenInverse
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperC2HolderLocalizedSource","PaperC2HolderActualSource","PaperC2HolderOriginalGraph","PaperC2HolderInverseJet","PaperC2HolderInverseChart","PaperC2HolderExponent","PaperC2HolderBoundaryPatch","PaperC2HolderGlobal","PaperHolderDistributionRegularity","PaperC2HolderGreenInverse"] : Array String) do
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
  for mod in (#["PaperC2HolderLocalizedSource","PaperC2HolderActualSource","PaperC2HolderOriginalGraph","PaperC2HolderInverseJet","PaperC2HolderInverseChart","PaperC2HolderExponent","PaperC2HolderBoundaryPatch","PaperC2HolderGlobal","PaperHolderDistributionRegularity","PaperC2HolderGreenInverse"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
