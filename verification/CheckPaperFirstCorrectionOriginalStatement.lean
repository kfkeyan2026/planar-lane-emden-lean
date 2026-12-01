import LeanChecker
import PaperFirstCorrectionActualFamily
import PaperCenterFirstSmoothLiftingC2
import PaperCenterFirstCanonicalGradientC2
import PaperCenterFirstLiftingParameterGradient
import PaperCenterFirstCanonicalMixedSlice
import PaperCenterFirstCanonicalQuadratic
import PaperCenterFirstKernelQuadratic
import PaperFirstCorrectionCanonicalTaylor
import PaperCenterFirstInteractionRegularity
import PaperFirstCorrectionActualFirstEndpoint
import PaperFirstCorrectionSingleAlgebra
import PaperFirstCorrectionActualSingleEndpoint
import PaperFirstCorrectionSingleThreshold
import PaperFirstCorrectionSameSingleFamily
import PaperFirstCorrectionForceC0Rate
import PaperFirstCorrectionActualZeroSelection
import PaperFirstCorrectionActualZeroAPI
import PaperFirstCorrectionOriginalZeroFamily
import PaperFirstCorrectionOriginalStatement
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperFirstCorrectionActualFamily","PaperCenterFirstSmoothLiftingC2","PaperCenterFirstCanonicalGradientC2","PaperCenterFirstLiftingParameterGradient","PaperCenterFirstCanonicalMixedSlice","PaperCenterFirstCanonicalQuadratic","PaperCenterFirstKernelQuadratic","PaperFirstCorrectionCanonicalTaylor","PaperCenterFirstInteractionRegularity","PaperFirstCorrectionActualFirstEndpoint","PaperFirstCorrectionSingleAlgebra","PaperFirstCorrectionActualSingleEndpoint","PaperFirstCorrectionSingleThreshold","PaperFirstCorrectionSameSingleFamily","PaperFirstCorrectionForceC0Rate","PaperFirstCorrectionActualZeroSelection","PaperFirstCorrectionActualZeroAPI","PaperFirstCorrectionOriginalZeroFamily","PaperFirstCorrectionOriginalStatement"] : Array String) do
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
  for mod in (#["PaperFirstCorrectionActualFamily","PaperCenterFirstSmoothLiftingC2","PaperCenterFirstCanonicalGradientC2","PaperCenterFirstLiftingParameterGradient","PaperCenterFirstCanonicalMixedSlice","PaperCenterFirstCanonicalQuadratic","PaperCenterFirstKernelQuadratic","PaperFirstCorrectionCanonicalTaylor","PaperCenterFirstInteractionRegularity","PaperFirstCorrectionActualFirstEndpoint","PaperFirstCorrectionSingleAlgebra","PaperFirstCorrectionActualSingleEndpoint","PaperFirstCorrectionSingleThreshold","PaperFirstCorrectionSameSingleFamily","PaperFirstCorrectionForceC0Rate","PaperFirstCorrectionActualZeroSelection","PaperFirstCorrectionActualZeroAPI","PaperFirstCorrectionOriginalZeroFamily","PaperFirstCorrectionOriginalStatement"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
