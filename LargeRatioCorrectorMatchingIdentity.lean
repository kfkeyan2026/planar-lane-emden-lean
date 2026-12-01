import LargeRatioCorrectorLambdaBudget
import MatchingLeadingConstants

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector
open RadialPower RadialPower.Matching

/-- Differentiate the actual mass hyperbola on its genuine open
finite-mass interval. No relation between target derivatives is assumed. -/
theorem actual_prescribed_mass_derivative_relation {κ:ℝ} (hκ:0<κ) :
    radialAP κ+κ^2*radialBP κ=0 := by
  let s := massRatioParameter globalSolution κ
  have hs : s∈finiteMassParameters globalSolution := (massRatioParameter_spec globalSolution hκ).1
  have ho : IsOpen (finiteMassParameters globalSolution) := by
    rw [(finite_mass_parameters_interval globalSolution).2]
    exact isOpen_Ioo
  have hd := shooting_masses_hasDerivAt globalSolution hs
  have hA := hd.1.differentiableAt.hasDerivAt
  have hB := hd.2.1.differentiableAt.hasDerivAt
  let F := fun t:ℝ => shootingMassA globalSolution t*shootingMassB globalSolution t-
    2*(shootingMassA globalSolution t+shootingMassB globalSolution t)
  have hF := (hA.mul hB).sub ((hA.add hB).const_mul 2)
  have he : F =ᶠ[𝓝 s] fun _ => (0:ℝ) := by
    filter_upwards [ho.mem_nhds hs] with t ht
    dsimp [F]
    exact sub_eq_zero.mpr (shooting_masses_identity globalSolution ht).2.2
  have hconst : HasDerivAt F 0 s := (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq he
  have hh := hF.unique hconst
  have hm := massRatioParameter_masses globalSolution hκ
  change deriv (shootingMassA globalSolution) s*shootingMassB globalSolution s+
    shootingMassA globalSolution s*deriv (shootingMassB globalSolution) s-
    2*(deriv (shootingMassA globalSolution) s+deriv (shootingMassB globalSolution) s)=0 at hh
  have ha : shootingMassA globalSolution s=2*(1+κ) := hm.1
  have hb : shootingMassB globalSolution s=2*(1+1/κ) := hm.2
  rw [ha,hb] at hh
  change radialAP κ*(2*(1+1/κ))+(2*(1+κ))*radialBP κ-2*(radialAP κ+radialBP κ)=0 at hh
  field_simp [hκ.ne'] at hh
  nlinarith

/-- Exact elimination of the actual shooting derivative from the two
actual matching equations, retaining the named true entire coefficients. -/
theorem actual_radialLambda_mass_formula {κ:ℝ} (hκ:0<κ) :
    let s := massRatioParameter globalSolution κ
    let c := (entireCoefficientMap globalSolution s).2.1
    let d := (entireCoefficientMap globalSolution s).2.2
    let a1 := (correctorMomentFamily globalSolution κ s).1.1
    let b1 := (correctorMomentFamily globalSolution κ s).1.2
    radialLambda κ=(c+κ^2*d-(a1+κ^2*b1)/(2*(1+1/κ)))/(2*(1+κ)^2) := by
  have hm := massRatioParameter_masses globalSolution hκ
  have hA : radialA κ=2*(1+κ) := hm.1
  have hB : radialB κ=2*(1+1/κ) := hm.2
  have hh := actual_leading_constants_solve hκ
  dsimp only [radialJu,radialJv] at hh
  rw [hA,hB] at hh
  exact matching_lambda_elimination hκ (actual_prescribed_mass_derivative_relation hκ) hh.1 hh.2

end RadialShooting.LargeRatioCorrector
