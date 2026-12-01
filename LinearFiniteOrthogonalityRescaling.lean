import LinearEntireTesting
import LinearPhysicalGramRescaling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory RadialShooting
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse

theorem translation_test_inner_coordinates {δ : ℝ} (hδ : 0 < δ)
    (χ : ℝ → ℝ) (ξ y : GramPlane) (i : Fin 2) :
    ProjectedLinear.translationTestingWeight χ δ ξ i (ξ+δ • y) =
      δ⁻¹^2*(χ (δ*‖y‖)*entireTranslationTest i y) := by
  have hs : δ⁻¹ • (ξ+δ • y-ξ)=y := by
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hδ.ne',one_smul]
  have hn : ‖ξ+δ • y-ξ‖=δ*‖y‖ := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
  simp only [ProjectedLinear.translationTestingWeight,hs,hn,entireTranslationTest]
  ring

/-- The original domain integral, with its genuine zero extension, is exactly
the expanding-domain rescaled translation test. -/
theorem original_translation_test_rescaling {Ω : Set GramPlane} (hΩ : MeasurableSet Ω)
    {δ : ℝ} (hδ : 0 < δ) (χ : ℝ → ℝ) (ξ : GramPlane) (i : Fin 2)
    (f : GramPlane → ℝ) :
    (∫x in Ω, ProjectedLinear.translationTestingWeight χ δ ξ i x*f x) =
      ∫y:GramPlane, χ (δ*‖y‖)*entireTranslationTest i y*
        Ω.indicator f (ξ+δ • y) := by
  classical
  rw [← integral_indicator hΩ]
  rw [plane_integral_affine_scale _ hδ ξ]
  have he (y : GramPlane) :
      Ω.indicator (fun x=>ProjectedLinear.translationTestingWeight χ δ ξ i x*f x)
        (ξ+δ • y) = δ⁻¹^2*(χ (δ*‖y‖)*entireTranslationTest i y*
          Ω.indicator f (ξ+δ • y)) := by
    by_cases hy : ξ+δ • y∈Ω
    · simp only [indicator_of_mem hy,translation_test_inner_coordinates hδ]
      ring
    · simp only [indicator_of_notMem hy,mul_zero]
  simp_rw [he]
  rw [integral_const_mul]
  field_simp

theorem bounded_continuous_zero_extension_measurable {Ω : Set GramPlane}
    (hΩ : MeasurableSet Ω) {f : GramPlane → ℝ} (hf : ContinuousOn f Ω) :
    Measurable (Ω.indicator f) := by
  classical
  exact hf.measurable_piecewise continuousOn_const hΩ

theorem original_translation_test_integrable {Ω : Set GramPlane}
    (hΩ : MeasurableSet Ω) {χ : ℝ → ℝ} (hχ : Continuous χ)
    {B : ℝ} (hB : ∀r,|χ r|≤B) {δ : ℝ} (hδ : 0<δ)
    (ξ : GramPlane) (i : Fin 2) {f : GramPlane → ℝ} (hf : ContinuousOn f Ω)
    {M : ℝ} (hM : 0≤M) (hb : ∀x∈Ω,|f x|≤M) :
    IntegrableOn (fun x=>ProjectedLinear.translationTestingWeight χ δ ξ i x*f x) Ω := by
  have hfm := bounded_continuous_zero_extension_measurable hΩ hf
  have hfb : ∀x,|Ω.indicator f x|≤M := by
    intro x
    by_cases hx : x∈Ω
    · simpa only [indicator_of_mem hx] using hb x hx
    · simpa only [indicator_of_notMem hx,abs_zero] using hM
  have hi := (ProjectedLinear.translationTestingWeight_integrable_bound hχ hB hδ ξ i).1
  have hip := hi.mul_bdd hfm.aestronglyMeasurable
    (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs] using hfb x))
  have he : Ω.indicator (fun x=>ProjectedLinear.translationTestingWeight χ δ ξ i x*f x) =
      (fun x=>ProjectedLinear.translationTestingWeight χ δ ξ i x*Ω.indicator f x) := by
    funext x
    by_cases hx : x∈Ω <;> simp [hx]
  apply (integrable_indicator_iff hΩ).mp
  rw [he]
  exact hip

end RadialPower.LinearInverse
