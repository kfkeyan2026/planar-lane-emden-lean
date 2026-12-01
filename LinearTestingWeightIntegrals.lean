import LinearTestingWeightBounds
import LinearPhysicalGramRescaling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set MeasureTheory RadialShooting
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem translationTestingWeight_continuous {χ : ℝ → ℝ} (hχ : Continuous χ)
    (δ : ℝ) (ξ : E) (j : Fin 2) : Continuous (translationTestingWeight χ δ ξ j) := by
  have hy : Continuous (fun x:E => δ⁻¹ • (x-ξ)) := by fun_prop
  have he : Continuous equalProfile := continuous_iff_continuousAt.mpr
    (fun r => (equalProfile_derivative r).continuousAt)
  exact (((hχ.comp (continuous_id.sub continuous_const).norm).mul continuous_const).mul
    (Real.continuous_exp.comp (he.comp hy.norm))).mul
    (((PiLp.continuous_apply 2 _ j).comp hy).div
      (continuous_const.add (hy.norm.pow 2)) (fun x => by positivity))

theorem translationTestingWeight_bubble_bound {χ : ℝ → ℝ} {B : ℝ}
    (hB : ∀r,|χ r|≤B) (δ : ℝ) (ξ x : E) (j : Fin 2) :
    |translationTestingWeight χ δ ξ j x|≤B*(δ⁻¹^2*Real.exp (equalProfile ‖δ⁻¹ • (x-ξ)‖)) := by
  have hB0 : 0≤B := (abs_nonneg (χ 0)).trans (hB 0)
  unfold translationTestingWeight
  dsimp only
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg δ⁻¹),abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (B*δ⁻¹^2*Real.exp (equalProfile ‖δ⁻¹ • (x-ξ)‖))*1 := by
      apply mul_le_mul _ (translation_coordinate_bound _ j) (abs_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hB _) (sq_nonneg _))
        (Real.exp_pos _).le
    _ = _ := by ring

theorem scaled_equal_bubble_integrable {δ : ℝ} (hδ : 0<δ) (ξ : E) :
    Integrable (fun x:E => δ⁻¹^2*Real.exp (equalProfile ‖δ⁻¹ • (x-ξ)‖)) := by
  have hW : Integrable (fun y:E => Real.exp (equalProfile ‖y‖)) :=
    (entire_plane_radial_integrable_iff _).mpr equalSolution_finite_mass.1
  have hh := (hW.comp_smul (inv_ne_zero hδ.ne')).comp_add_right (-ξ)
  simpa only [sub_eq_add_neg] using hh.const_mul (δ⁻¹^2)

theorem scaled_equal_bubble_integral {δ : ℝ} (hδ : 0<δ) (ξ : E) :
    (∫x:E,δ⁻¹^2*Real.exp (equalProfile ‖δ⁻¹ • (x-ξ)‖))=
      ∫y:E,Real.exp (equalProfile ‖y‖) := by
  rw [LinearInverse.plane_integral_affine_scale _ hδ ξ]
  have he (y:E) : δ⁻¹ • (ξ+δ • y-ξ)=y := by
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hδ.ne',one_smul]
  simp_rw [he]
  rw [integral_const_mul]
  field_simp

/-- Genuine whole-plane integrability and a common L1 bound independent of
the concentration scale and center. Restriction gives the same domain bound. -/
theorem translationTestingWeight_integrable_bound {χ : ℝ → ℝ} (hχ : Continuous χ)
    {B δ : ℝ} (hB : ∀r,|χ r|≤B) (hδ : 0<δ) (ξ : E) (j : Fin 2) :
    Integrable (translationTestingWeight χ δ ξ j) ∧
      (∫x:E,|translationTestingWeight χ δ ξ j x|)≤B*(∫y:E,Real.exp (equalProfile ‖y‖)) := by
  have hi := (scaled_equal_bubble_integrable hδ ξ).const_mul B
  have hb := ae_of_all volume (fun x => translationTestingWeight_bubble_bound hB δ ξ x j)
  have hq : Integrable (translationTestingWeight χ δ ξ j) := hi.mono'
    (translationTestingWeight_continuous hχ δ ξ j).aestronglyMeasurable hb
  refine ⟨hq,?_⟩
  have hh := integral_mono_ae hq.norm hi hb
  simpa only [Real.norm_eq_abs,integral_const_mul,scaled_equal_bubble_integral hδ ξ] using hh

end RadialPower.ProjectedLinear
