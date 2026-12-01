import LinearTranslationGramEntries
import ResidualWeightFacts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set MeasureTheory RadialShooting
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

def translationTestingWeight (χ : ℝ → ℝ) (δ : ℝ) (ξ : E) (j : Fin 2) (x : E) : ℝ :=
  let y := δ⁻¹ • (x-ξ)
  χ ‖x-ξ‖ * δ⁻¹^2 * Real.exp (equalProfile ‖y‖) * (y j/(8+‖y‖^2))

theorem translation_coordinate_bound (y : E) (j : Fin 2) : |y j/(8+‖y‖^2)|≤1 := by
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<8+‖y‖^2)]
  apply (div_le_one (by positivity : (0:ℝ)<8+‖y‖^2)).mpr
  have hc : |y j|≤‖y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y j
  nlinarith [sq_nonneg (‖y‖-1/2)]

theorem equal_profile_weight_decay {σ r : ℝ} (hσ : σ≤2) (hr : 0≤r) :
    Real.exp (equalProfile r)≤256/(1+r)^(2+σ) := by
  have hb : 1≤1+r := by linarith
  have hpow : (1+r)^(2+σ)≤(1+r)^4 := by
    calc
      _ ≤ (1+r)^(4:ℝ) := Real.rpow_le_rpow_of_exponent_le hb (by linarith)
      _ = (1+r)^4 := by norm_num
  have hs : (1+r)^2≤2*(8+r^2) := by nlinarith [sq_nonneg (r-1)]
  have hs2 : (1+r)^4≤4*(8+r^2)^2 := by
    nlinarith [sq_nonneg (2*(8+r^2)-(1+r)^2)]
  rw [equalProfile_exp]
  apply (div_le_div_iff₀ (by positivity : (0:ℝ)<(8+r^2)^2)
    (by positivity : (0:ℝ)<(1+r)^(2+σ))).mpr
  nlinarith [hpow.trans hs2]

/-- The literal manuscript Q is controlled by the same physical weight, with
a constant independent of the positive concentration scale and the center. -/
theorem translationTestingWeight_bound {χ : ℝ → ℝ} {B σ δ : ℝ}
    (hB : ∀r,|χ r|≤B) (hσ : σ≤2) (hδ : 0<δ) (ξ x : E) (j : Fin 2) :
    |translationTestingWeight χ δ ξ j x|≤256*B*Residual.scaledBubbleWeight σ δ ξ x := by
  let y := δ⁻¹ • (x-ξ)
  have hB0 : 0≤B := (abs_nonneg (χ 0)).trans (hB 0)
  have hy : ‖y‖=‖x-ξ‖/δ := by
    simp only [y,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hδ]
    ring
  have hw := equal_profile_weight_decay hσ (norm_nonneg y)
  have hz := translation_coordinate_bound y j
  change |χ ‖x-ξ‖*δ⁻¹^2*Real.exp (equalProfile ‖y‖)*(y j/(8+‖y‖^2))|≤_
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg δ⁻¹),abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (B*δ⁻¹^2)*(256/(1+‖y‖)^(2+σ))*1 := by
      apply mul_le_mul _ hz (abs_nonneg _) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hB _) (sq_nonneg _)) hw
        (Real.exp_pos _).le (by positivity)
    _ = 256*B*Residual.scaledBubbleWeight σ δ ξ x := by
      rw [hy]
      dsimp [Residual.scaledBubbleWeight]
      field_simp

end RadialPower.ProjectedLinear
