import ReducedSingleCutoffGram
import ReducedTestingWeightDerivative
import LinearPhysicalGramRescaling
import LinearMatchedTestingIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open ProjectedLinear LinearInverse ProjectionCell RadialShooting PlanarRadial Geometric
local notation "E" => EuclideanSpace ℝ (Fin 2)

def physicalSingleTranslationIntegrand {p κ s : ℝ} (a : PowerSolution p (κ*p) s)
    (χ : ℝ → ℝ) (L : ℝ) (ξ : E) (i j : Fin 2) (x : E) : ℝ :=
  translationTestingWeight χ (Real.exp (-L)) ξ i x *
    (p*Real.exp (-L)*fderiv ℝ
      (physicalRadialComponent (amplitudeU p (κ*p) L) (κ*p) (Real.exp (-L)) ξ a.u) x
        (EuclideanSpace.basisFun (Fin 2) ℝ j) +
     p*Real.exp (-L)*fderiv ℝ
      (physicalRadialComponent (amplitudeV p (κ*p) L) p (Real.exp (-L)) ξ a.v) x
        (EuclideanSpace.basisFun (Fin 2) ℝ j))

theorem physical_single_testing_inner_coordinates {p κ s : ℝ}
    (a : PowerSolution p (κ*p) s) (hp : 0 < p) (hκ : 0 < κ)
    (χ : ℝ → ℝ) (L : ℝ) (ξ y : E) (i j : Fin 2) :
    physicalSingleTranslationIntegrand a χ L ξ i j (ξ+Real.exp (-L) • y)=
      (Real.exp (-L))⁻¹^2*(χ (Real.exp (-L)*‖y‖)*
        finiteTranslationGramEntry a (amplitudeU p (κ*p) L/κ) (amplitudeV p (κ*p) L) i j y) := by
  have hδ : 0 < Real.exp (-L) := Real.exp_pos _
  have hs : (Real.exp (-L))⁻¹ • (ξ+Real.exp (-L) • y-ξ)=y := by
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hδ.ne',one_smul]
  have hn : ‖ξ+Real.exp (-L) • y-ξ‖=Real.exp (-L)*‖y‖ := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
  have hd := actual_physical_translation_pair a hp hκ L ξ y j
  dsimp only at hd
  simp only [physicalSingleTranslationIntegrand,translationTestingWeight,hs,hn,hd.1,hd.2,
    finiteTranslationGramEntry]
  ring

theorem physical_single_testing_integral {p κ s : ℝ}
    (a : PowerSolution p (κ*p) s) (hp : 0 < p) (hκ : 0 < κ)
    (χ : ℝ → ℝ) (L : ℝ) (ξ : E) (i j : Fin 2) :
    (∫ x:E,physicalSingleTranslationIntegrand a χ L ξ i j x)=
      ∫ y:E,χ (Real.exp (-L)*‖y‖)*
        finiteTranslationGramEntry a (amplitudeU p (κ*p) L/κ) (amplitudeV p (κ*p) L) i j y := by
  rw [plane_integral_affine_scale _ (Real.exp_pos (-L)) ξ]
  simp_rw [physical_single_testing_inner_coordinates a hp hκ χ L ξ]
  rw [integral_const_mul]
  field_simp

theorem physical_single_testing_integrable {p κ s : ℝ}
    (a : PowerSolution p (κ*p) s) (hp : 0 < p) (hκ : 0 < κ)
    {χ : ℝ → ℝ} (hχ : Continuous χ) {B : ℝ} (hB : ∀ r,|χ r| ≤ B)
    (L : ℝ) (ξ : E) (i j : Fin 2) :
    Integrable (physicalSingleTranslationIntegrand a χ L ξ i j) := by
  have hi := finiteTranslationGramEntry_integrable a hp (mul_pos hκ hp)
    (cu:=amplitudeU p (κ*p) L/κ) (cv:=amplitudeV p (κ*p) L)
    (div_nonneg (Real.exp_pos _).le hκ.le) (Real.exp_pos _).le i j
  have hc : Continuous (fun y:E => χ (Real.exp (-L)*‖y‖)) :=
    hχ.comp (continuous_const.mul continuous_norm)
  have hci := hi.bdd_mul hc.aestronglyMeasurable (ae_of_all volume (fun y => by
    simpa only [Real.norm_eq_abs] using hB (Real.exp (-L)*‖y‖)))
  have he : Integrable (fun y:E => physicalSingleTranslationIntegrand a χ L ξ i j
      (ξ+Real.exp (-L) • y)) := by
    simpa only [physical_single_testing_inner_coordinates a hp hκ χ L ξ] using
      hci.const_mul ((Real.exp (-L))⁻¹^2)
  have ht := (integrable_comp_smul_iff (volume:Measure E)
    (fun x => physicalSingleTranslationIntegrand a χ L ξ i j (ξ+x)) (Real.exp_pos (-L)).ne').mp he
  simpa only [add_neg_cancel_left] using ht.comp_add_left (-ξ)

theorem physical_single_testing_ball_integral {p κ t ell ρ : ℝ}
    (a : PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t/p))
    (hp : 0 < p) (hκ : 0 < κ) (hρ : 0 < ρ) {χ : ℝ → ℝ}
    (hcut : ∀ r,2*ρ ≤ r → χ r=0) (ξ : E) (i j : Fin 2) :
    (∫ x in ball ξ (3*ρ),physicalSingleTranslationIntegrand a χ
      (p*concentrationRate κ+ell) ξ i j x)=actualSingleCutoffGramEntry p κ t ell a χ i j := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact physical_single_testing_integral a hp hκ χ (p*concentrationRate κ+ell) ξ i j
  · intro x hx
    have hx' : 3*ρ ≤ ‖x-ξ‖ := by simpa only [mem_ball,dist_eq_norm,not_lt] using hx
    simp only [physicalSingleTranslationIntegrand,translationTestingWeight,
      hcut _ (by linarith),zero_mul]

end RadialPower.ReducedEquations
