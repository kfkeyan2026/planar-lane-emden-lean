import LeanChecker
import PaperTubeUniquenessActualEnlarged
import PaperTubeUniquenessFamilyForce
import PaperTubeUniquenessPolynomial
import PaperTubeFamilyFields
import PaperTubePeakCenterSeparation
import PaperTubeFamilyInjectivity
import PaperTubeUniquenessConstructedMembership
import PaperTubeUniquenessClassicalPoisson
import PaperTubeUniquenessProjectedEquation
import PaperTubeUniquenessActualClassicalComparison
import PaperTubeUniquenessActualRigidity
import PaperTubeLabelRefinement
import PaperTubeUniqueRepresentation
import PaperTubeUniquenessOriginalFamily
import PaperTubeNondegenerateIsolation
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperTubeUniquenessActualEnlarged","PaperTubeUniquenessFamilyForce","PaperTubeUniquenessPolynomial","PaperTubeFamilyFields","PaperTubePeakCenterSeparation","PaperTubeFamilyInjectivity","PaperTubeUniquenessConstructedMembership","PaperTubeUniquenessClassicalPoisson","PaperTubeUniquenessProjectedEquation","PaperTubeUniquenessActualClassicalComparison","PaperTubeUniquenessActualRigidity","PaperTubeLabelRefinement","PaperTubeUniqueRepresentation","PaperTubeUniquenessOriginalFamily","PaperTubeNondegenerateIsolation"] : Array String) do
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
  for mod in (#["PaperTubeUniquenessActualEnlarged","PaperTubeUniquenessFamilyForce","PaperTubeUniquenessPolynomial","PaperTubeFamilyFields","PaperTubePeakCenterSeparation","PaperTubeFamilyInjectivity","PaperTubeUniquenessConstructedMembership","PaperTubeUniquenessClassicalPoisson","PaperTubeUniquenessProjectedEquation","PaperTubeUniquenessActualClassicalComparison","PaperTubeUniquenessActualRigidity","PaperTubeLabelRefinement","PaperTubeUniqueRepresentation","PaperTubeUniquenessOriginalFamily","PaperTubeNondegenerateIsolation"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
