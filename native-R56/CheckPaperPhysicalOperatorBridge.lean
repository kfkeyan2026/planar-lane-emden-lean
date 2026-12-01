import LeanChecker
import PaperSchurApproximation
import PaperCompactCompression
import PaperReverseSchur
import PaperInertia
import PaperSpectralGap
import PaperPositiveGap
import PaperGalerkin
import PaperRelativeIndex
import PaperProjectedSchur
import PaperSchurSquare
import PaperHessianRotation
import PaperHessianGalerkin
import PublicHilbertExhaustion
import PaperBasisIndex
import PaperSchurFiniteIndex
import PublicOrthogonalAssembly
import PublicCountableHilbertBasis
import PaperPhysicalOperatorBridge
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperSchurApproximation","PaperCompactCompression","PaperReverseSchur","PaperInertia","PaperSpectralGap","PaperPositiveGap","PaperGalerkin","PaperRelativeIndex","PaperProjectedSchur","PaperSchurSquare","PaperHessianRotation","PaperHessianGalerkin","PublicHilbertExhaustion","PaperBasisIndex","PaperSchurFiniteIndex","PublicOrthogonalAssembly","PublicCountableHilbertBasis","PaperPhysicalOperatorBridge"] : Array String) do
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
  for mod in (#["PaperSchurApproximation","PaperCompactCompression","PaperReverseSchur","PaperInertia","PaperSpectralGap","PaperPositiveGap","PaperGalerkin","PaperRelativeIndex","PaperProjectedSchur","PaperSchurSquare","PaperHessianRotation","PaperHessianGalerkin","PublicHilbertExhaustion","PaperBasisIndex","PaperSchurFiniteIndex","PublicOrthogonalAssembly","PublicCountableHilbertBasis","PaperPhysicalOperatorBridge"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
