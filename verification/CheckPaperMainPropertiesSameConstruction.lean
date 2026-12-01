import LeanChecker
import PaperConstructedNondegenerateMomentIdentity
import PaperConstructedNondegenerateMomentBound
import PaperConstructedNondegenerateMomentUniform
import PaperConstructedNondegenerateMomentOperator
import PaperConstructedNondegenerateMomentInvertible
import PaperConstructedNondegenerateMomentCLM
import PaperConstructedNondegenerateChosenC1
import PaperConstructedNondegenerateActualTangents
import PaperConstructedNondegenerateChosenFamily
import PaperConstructedNondegenerateFamilyAPI
import PaperConstructedNondegenerateDifferentialBuilder
import PaperConstructedNondegenerateDifferentialSupply
import PaperConstructedNondegenerateActualMomentEquiv
import PaperConstructedNondegenerateForceDomination
import PaperConstructedNondegenerateMultiplierDerivative
import PaperConstructedNondegenerateActualKernel
import PaperConstructedNondegeneratePositiveSolution
import PaperConstructedNondegenerateClassicalKernel
import PaperConstructedNondegenerateConclusion
import PaperConstructedNondegenerateActualConclusion
import PaperConstructedNondegenerateOriginalFamily
import PaperConstructedNondegenerateOriginalStatement
import PaperMainPropertiesChosenNondegenerate
import PaperMainPropertiesStatement
import PaperMainPropertiesOriginalStatement
import PaperMainPropertiesSameConstruction
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperConstructedNondegenerateMomentIdentity","PaperConstructedNondegenerateMomentBound","PaperConstructedNondegenerateMomentUniform","PaperConstructedNondegenerateMomentOperator","PaperConstructedNondegenerateMomentInvertible","PaperConstructedNondegenerateMomentCLM","PaperConstructedNondegenerateChosenC1","PaperConstructedNondegenerateActualTangents","PaperConstructedNondegenerateChosenFamily","PaperConstructedNondegenerateFamilyAPI","PaperConstructedNondegenerateDifferentialBuilder","PaperConstructedNondegenerateDifferentialSupply","PaperConstructedNondegenerateActualMomentEquiv","PaperConstructedNondegenerateForceDomination","PaperConstructedNondegenerateMultiplierDerivative","PaperConstructedNondegenerateActualKernel","PaperConstructedNondegeneratePositiveSolution","PaperConstructedNondegenerateClassicalKernel","PaperConstructedNondegenerateConclusion","PaperConstructedNondegenerateActualConclusion","PaperConstructedNondegenerateOriginalFamily","PaperConstructedNondegenerateOriginalStatement","PaperMainPropertiesChosenNondegenerate","PaperMainPropertiesStatement","PaperMainPropertiesOriginalStatement","PaperMainPropertiesSameConstruction"] : Array String) do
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
  for mod in (#["PaperConstructedNondegenerateMomentIdentity","PaperConstructedNondegenerateMomentBound","PaperConstructedNondegenerateMomentUniform","PaperConstructedNondegenerateMomentOperator","PaperConstructedNondegenerateMomentInvertible","PaperConstructedNondegenerateMomentCLM","PaperConstructedNondegenerateChosenC1","PaperConstructedNondegenerateActualTangents","PaperConstructedNondegenerateChosenFamily","PaperConstructedNondegenerateFamilyAPI","PaperConstructedNondegenerateDifferentialBuilder","PaperConstructedNondegenerateDifferentialSupply","PaperConstructedNondegenerateActualMomentEquiv","PaperConstructedNondegenerateForceDomination","PaperConstructedNondegenerateMultiplierDerivative","PaperConstructedNondegenerateActualKernel","PaperConstructedNondegeneratePositiveSolution","PaperConstructedNondegenerateClassicalKernel","PaperConstructedNondegenerateConclusion","PaperConstructedNondegenerateActualConclusion","PaperConstructedNondegenerateOriginalFamily","PaperConstructedNondegenerateOriginalStatement","PaperMainPropertiesChosenNondegenerate","PaperMainPropertiesStatement","PaperMainPropertiesOriginalStatement","PaperMainPropertiesSameConstruction"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
