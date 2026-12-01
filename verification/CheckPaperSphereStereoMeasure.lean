import LeanChecker
import PaperMorseSelectedCoefficient
import PaperSpherePolynomial
import PaperSphereHilbert
import PaperSpherePolynomialEnergy
import PaperSphereWeakSpectrum
import PaperSphereWeakEnergy
import PaperSphereH1Index
import PaperMorseLocalSpectralBlowup
import PaperMorseActualSpectralBlowup
import PaperSphereInvariantMeasure
import PaperSphereStereoCoordinates
import PaperSphereStereoLaplacian
import PaperSphereStereoMetric
import PaperMorseBoundedSourceMass
import PaperSphereStereoPolynomial
import PaperMorseScaledCutoff
import PaperSphereStereoDecay
import PaperMorseCutoffDecayIntegral
import PaperMorseCutoffExhaustion
import PaperMorseDecayingTest
import PaperSphereStereoIntegrability
import PaperSphereStereoInvariance
import PaperMorsePlaneSourceMass
import PaperSphereStereoMeasure
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allow := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in (#["PaperMorseSelectedCoefficient","PaperSpherePolynomial","PaperSphereHilbert","PaperSpherePolynomialEnergy","PaperSphereWeakSpectrum","PaperSphereWeakEnergy","PaperSphereH1Index","PaperMorseLocalSpectralBlowup","PaperMorseActualSpectralBlowup","PaperSphereInvariantMeasure","PaperSphereStereoCoordinates","PaperSphereStereoLaplacian","PaperSphereStereoMetric","PaperMorseBoundedSourceMass","PaperSphereStereoPolynomial","PaperMorseScaledCutoff","PaperSphereStereoDecay","PaperMorseCutoffDecayIntegral","PaperMorseCutoffExhaustion","PaperMorseDecayingTest","PaperSphereStereoIntegrability","PaperSphereStereoInvariance","PaperMorsePlaneSourceMass","PaperSphereStereoMeasure"] : Array String) do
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
  for mod in (#["PaperMorseSelectedCoefficient","PaperSpherePolynomial","PaperSphereHilbert","PaperSpherePolynomialEnergy","PaperSphereWeakSpectrum","PaperSphereWeakEnergy","PaperSphereH1Index","PaperMorseLocalSpectralBlowup","PaperMorseActualSpectralBlowup","PaperSphereInvariantMeasure","PaperSphereStereoCoordinates","PaperSphereStereoLaplacian","PaperSphereStereoMetric","PaperMorseBoundedSourceMass","PaperSphereStereoPolynomial","PaperMorseScaledCutoff","PaperSphereStereoDecay","PaperMorseCutoffDecayIntegral","PaperMorseCutoffExhaustion","PaperMorseDecayingTest","PaperSphereStereoIntegrability","PaperSphereStereoInvariance","PaperMorsePlaneSourceMass","PaperSphereStereoMeasure"] : Array String) do
    replayFromImports mod.toName
    IO.println s!"KERNEL_OK {mod}"

#eval kernelForPaper
