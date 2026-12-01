import ReducedWeightedKernelDerivative
import ReducedTestingWeightDerivative
import LinearTestingSourceBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.Matching
open ReducedEquations ProjectedLinear Residual RadialShooting
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The literal dilation derivative of the density with its two-dimensional
Jacobian prefactor. It is used for transport, not a new assumed source. -/
def testingDilationKernel (j : Fin 2) (y : E) : ℝ :=
  2*normalizedTranslationKernel j y + fderiv ℝ (normalizedTranslationKernel j) y y

theorem testingDilationKernel_continuous (j : Fin 2) : Continuous (testingDilationKernel j) := by
  exact (continuous_const.mul (normalizedTranslationKernel_contDiff j).continuous).add
    (((normalizedTranslationKernel_contDiff j).continuous_fderiv (by simp)).clm_apply continuous_id)

theorem testingDilationKernel_bound (j : Fin 2) (y : E) :
    |testingDilationKernel j y| ≤ 9*Real.exp (equalProfile ‖y‖) := by
  have hd : |fderiv ℝ (normalizedTranslationKernel j) y y| ≤
      7*Real.exp (equalProfile ‖y‖) := by
    have hh := (fderiv ℝ (normalizedTranslationKernel j) y).le_opNorm y
    rw [Real.norm_eq_abs, mul_comm] at hh
    exact hh.trans (normalizedTranslationKernel_weighted_derivative_bound j y)
  have hk := normalizedTranslationKernel_bound j y
  unfold testingDilationKernel
  calc
    _ ≤ |2*normalizedTranslationKernel j y| + |fderiv ℝ (normalizedTranslationKernel j) y y| := abs_add_le _ _
    _ = 2*|normalizedTranslationKernel j y| + |fderiv ℝ (normalizedTranslationKernel j) y y| := by
      rw [abs_mul]; norm_num
    _ ≤ _ := by linarith

def scaledTestingDilation (χ : ℝ → ℝ) (δ : ℝ) (ξ : E) (j : Fin 2) (x : E) : ℝ :=
  χ ‖x-ξ‖ * δ⁻¹^2 * testingDilationKernel j (δ⁻¹ • (x-ξ))

theorem scaledTestingDilation_continuous {χ : ℝ → ℝ} (hχ : Continuous χ)
    (δ : ℝ) (ξ : E) (j : Fin 2) : Continuous (scaledTestingDilation χ δ ξ j) := by
  have hy : Continuous (fun x : E => δ⁻¹ • (x-ξ)) := by fun_prop
  exact ((hχ.comp ((continuous_id.sub continuous_const).norm)).mul continuous_const).mul
    ((testingDilationKernel_continuous j).comp hy)

theorem scaledTestingDilation_bubble_bound {χ : ℝ → ℝ} {B : ℝ}
    (hB : ∀ r, |χ r| ≤ B) (δ : ℝ) (ξ x : E) (j : Fin 2) :
    |scaledTestingDilation χ δ ξ j x| ≤
      (9*B)*(δ⁻¹^2*Real.exp (equalProfile ‖δ⁻¹ • (x-ξ)‖)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  unfold scaledTestingDilation
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg δ⁻¹)]
  calc
    _ ≤ (B*δ⁻¹^2)*(9*Real.exp (equalProfile ‖δ⁻¹ • (x-ξ)‖)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hB _) (sq_nonneg _))
        (testingDilationKernel_bound j _) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem scaledTestingDilation_integrable_bound {χ : ℝ → ℝ} (hχ : Continuous χ)
    {B δ : ℝ} (hB : ∀ r, |χ r| ≤ B) (hδ : 0 < δ) (ξ : E) (j : Fin 2) :
    Integrable (scaledTestingDilation χ δ ξ j) ∧
      ∀ A : Set E, (∫ x in A, |scaledTestingDilation χ δ ξ j x|) ≤
        (9*B)*(∫ y : E, Real.exp (equalProfile ‖y‖)) := by
  have hi := (scaled_equal_bubble_integrable hδ ξ).const_mul (9*B)
  have hbd := ae_of_all volume (fun x => scaledTestingDilation_bubble_bound hB δ ξ x j)
  have hmem : Integrable (scaledTestingDilation χ δ ξ j) :=
    hi.mono' (scaledTestingDilation_continuous hχ δ ξ j).aestronglyMeasurable hbd
  refine ⟨hmem,?_⟩
  intro A
  calc
    _ ≤ ∫ x : E, |scaledTestingDilation χ δ ξ j x| :=
      setIntegral_le_integral hmem.norm (ae_of_all _ (fun _ => abs_nonneg _))
    _ ≤ _ := by
      have hh := integral_mono_ae hmem.norm hi hbd
      simpa only [Real.norm_eq_abs, integral_const_mul, scaled_equal_bubble_integral hδ ξ] using hh

theorem scaledTestingDilation_weight_bound {χ : ℝ → ℝ} {B σ δ : ℝ}
    (hB : ∀ r, |χ r| ≤ B) (hσ : σ ≤ 2) (hδ : 0 < δ) (ξ x : E) (j : Fin 2) :
    |scaledTestingDilation χ δ ξ j x| ≤ 2304*B*scaledBubbleWeight σ δ ξ x := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hy : ‖δ⁻¹ • (x-ξ)‖ = ‖x-ξ‖/δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ]
    ring
  calc
    _ ≤ (9*B)*(δ⁻¹^2*Real.exp (equalProfile ‖δ⁻¹ • (x-ξ)‖)) :=
      scaledTestingDilation_bubble_bound hB δ ξ x j
    _ ≤ (9*B)*(δ⁻¹^2*(256/(1+‖δ⁻¹ • (x-ξ)‖)^(2+σ))) := by
      gcongr
      exact equal_profile_weight_decay hσ (norm_nonneg _)
    _ = _ := by
      rw [hy]
      dsimp [scaledBubbleWeight]
      field_simp
      ring

theorem scaledTestingDilation_star_bound {n : ℕ} {χ : ℝ → ℝ} {B σ : ℝ}
    (hB : ∀ r, |χ r| ≤ B) (hσ : σ ≤ 2) (δ : Fin n → ℝ) (hδ : ∀ i, 0 < δ i)
    (ξ : Fin n → E) (i : Fin n) (j : Fin 2) (Ω : Set E) :
    starGauge Ω (residualWeight σ δ ξ) (scaledTestingDilation χ (δ i) (ξ i) j) ≤ 2304*B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  apply (starGauge_bound (by positivity : 0 ≤ 2304*B) ?_).2
  intro x _hx
  apply (div_le_iff₀ (zero_lt_one.trans_le (residualWeight_bounds σ δ ξ hδ x).1)).2
  exact (scaledTestingDilation_weight_bound hB hσ (hδ i) (ξ i) x j).trans
    (mul_le_mul_of_nonneg_left ((residualWeight_bounds σ δ ξ hδ x).2 i) (by positivity))

end RadialPower.Matching
