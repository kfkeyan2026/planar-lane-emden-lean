import LeanChecker
import OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Ball
import PaperOAIHalfBallExtension
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["OAI.Analysis.PDE.Schauder.Calculus.Boundary.Glue","OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Glue","OAI.Analysis.Normed.Function.Sobolev.Reflection.Coefficients","OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Moments","OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Map","OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Taylor","OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension","OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Local","OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Ball","PaperOAIHalfBallExtension"] : Array String) do
    let some idx := env.getModuleIdx? mod.toName | throwError "no such module {mod}"
    let mut count : Nat := 0
    for info in env.header.moduleData[idx.toNat]!.constants do
      if info.isAxiom then throwError "new axiom {info.name}"
      unless info.isTheorem || info.isDefinition do continue
      let ax ← collectAxioms info.name
      unless ax.all allow.contains do throwError "{info.name}: {ax}"
      count := count+1
    logInfo m!"AXIOMS_OK {mod} declarations={count}"
unsafe def replayOAI : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  for mod in (#["OAI.Analysis.PDE.Schauder.Calculus.Boundary.Glue","OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Glue","OAI.Analysis.Normed.Function.Sobolev.Reflection.Coefficients","OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Moments","OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Map","OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Taylor","OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension","OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Local","OAI.Analysis.Calculus.FiniteExtension.Halfspace.Extension.Ball","PaperOAIHalfBallExtension"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"
#eval replayOAI
