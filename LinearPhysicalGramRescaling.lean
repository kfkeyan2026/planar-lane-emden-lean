import LinearPhysicalTranslationIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
noncomputable section

namespace RadialPower.LinearInverse
open ProjectionCell

def physicalTranslationTestingIntegrand {p κ s : ℝ} (a : PowerSolution p (κ*p) s)
    (χ : ℝ → ℝ) (L : ℝ) (ξ : GramPlane) (i j : Fin 2) (x : GramPlane) : ℝ :=
  let δ := Real.exp (-L)
  let y := δ⁻¹ • (x-ξ)
  (χ ‖x-ξ‖ * δ⁻¹^2 * Real.exp (equalProfile ‖y‖) * (y i/(8+‖y‖^2))) *
    (χ ‖x-ξ‖ * (p*δ*fderiv ℝ
      (physicalRadialComponent (amplitudeU p (κ*p) L) (κ*p) δ ξ a.u) x
        (EuclideanSpace.basisFun (Fin 2) ℝ j) + p*δ*fderiv ℝ
      (physicalRadialComponent (amplitudeV p (κ*p) L) p δ ξ a.v) x
        (EuclideanSpace.basisFun (Fin 2) ℝ j)))

theorem physical_testing_inner_coordinates {p κ s : ℝ} (a : PowerSolution p (κ*p) s)
    (hp : 0 < p) (hκ : 0 < κ) (χ : ℝ → ℝ) (L : ℝ) (ξ y : GramPlane) (i j : Fin 2) :
    physicalTranslationTestingIntegrand a χ L ξ i j (ξ+Real.exp (-L) • y) =
      (Real.exp (-L))⁻¹^2 * ((χ (Real.exp (-L)*‖y‖))^2 *
        finiteTranslationGramEntry a (amplitudeU p (κ*p) L/κ) (amplitudeV p (κ*p) L) i j y) := by
  have hδ : 0 < Real.exp (-L) := Real.exp_pos _
  have hscale : (Real.exp (-L))⁻¹ • (ξ+Real.exp (-L) • y-ξ) = y := by
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hδ.ne',one_smul]
  have hn : ‖ξ+Real.exp (-L) • y-ξ‖ = Real.exp (-L)*‖y‖ := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
  have hd := actual_physical_translation_pair a hp hκ L ξ y j
  dsimp only at hd
  simp only [physicalTranslationTestingIntegrand,hscale,hn,hd.1,hd.2,finiteTranslationGramEntry]
  ring

theorem plane_integral_affine_scale (g : GramPlane → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (ξ : GramPlane) : (∫ x : GramPlane, g x) = δ^2*(∫ y : GramPlane, g (ξ+δ • y)) := by
  have hh := Measure.integral_comp_smul_of_nonneg (volume : Measure GramPlane)
    (fun x => g (ξ+x)) δ (hR := hδ.le)
  have hdim : Module.finrank ℝ GramPlane = 2 := by simp [GramPlane,MassPlane,RadialLaplacian.Plane]
  simp only [hdim,smul_eq_mul,integral_add_left_eq_self] at hh
  rw [hh]
  field_simp [hδ.ne']

theorem physical_testing_integral_eq {p κ s : ℝ} (a : PowerSolution p (κ*p) s)
    (hp : 0 < p) (hκ : 0 < κ) (χ : ℝ → ℝ) (L : ℝ) (ξ : GramPlane) (i j : Fin 2) :
    (∫ x : GramPlane, physicalTranslationTestingIntegrand a χ L ξ i j x) =
      ∫ y : GramPlane, (χ (Real.exp (-L)*‖y‖))^2 *
        finiteTranslationGramEntry a (amplitudeU p (κ*p) L/κ) (amplitudeV p (κ*p) L) i j y := by
  rw [plane_integral_affine_scale _ (Real.exp_pos (-L)) ξ]
  simp_rw [physical_testing_inner_coordinates a hp hκ χ L ξ]
  rw [integral_const_mul]
  field_simp

theorem physical_testing_integrable {p κ s : ℝ} (a : PowerSolution p (κ*p) s)
    (hp : 0 < p) (hκ : 0 < κ) {χ : ℝ → ℝ} (hχ : Continuous χ)
    {B : ℝ} (hB : ∀ r, |χ r| ≤ B) (L : ℝ) (ξ : GramPlane) (i j : Fin 2) :
    Integrable (physicalTranslationTestingIntegrand a χ L ξ i j) := by
  have hA : 0 ≤ amplitudeU p (κ*p) L/κ := div_nonneg (Real.exp_pos _).le hκ.le
  have hC : 0 ≤ amplitudeV p (κ*p) L := (Real.exp_pos _).le
  have hi := finite_gram_cutoff_integrable a hp (mul_pos hκ hp) hχ hB
    (Real.exp (-L)) hA hC i j
  have he : Integrable (fun y : GramPlane => physicalTranslationTestingIntegrand a χ L ξ i j
      (ξ+Real.exp (-L) • y)) := by
    simpa only [physical_testing_inner_coordinates a hp hκ χ L ξ] using
      hi.const_mul ((Real.exp (-L))⁻¹^2)
  have ht := (integrable_comp_smul_iff (volume : Measure GramPlane)
    (fun x => physicalTranslationTestingIntegrand a χ L ξ i j (ξ+x)) (Real.exp_pos (-L)).ne').mp he
  simpa only [add_neg_cancel_left] using ht.comp_add_left (-ξ)

end RadialPower.LinearInverse
