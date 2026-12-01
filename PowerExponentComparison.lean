import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set

namespace PlanarPDE

/-- A constant uniform in the power and the base on a bounded nonnegative interval. -/
noncomputable def powerComparisonConstant (a M : ℝ) : ℝ := 1 / a + (max 1 M) ^ 2

lemma powerComparisonConstant_pos {a M : ℝ} (ha : 0 < a) :
    0 < powerComparisonConstant a M := by
  unfold powerComparisonConstant
  positivity

lemma exponent_derivative_bound {a M t γ : ℝ}
    (ha : 0 < a) (ht : 0 < t) (htM : t ≤ M) (hγ : γ ∈ Icc a 1) :
    |Real.log t * t ^ γ| ≤ powerComparisonConstant a M := by
  by_cases ht1 : t ≤ 1
  · have h := (Real.abs_log_mul_self_rpow_lt t γ ht ht1 (ha.trans_le hγ.1)).le
    have hdiv : 1 / γ ≤ 1 / a := one_div_le_one_div_of_le ha hγ.1
    exact (h.trans hdiv).trans (le_add_of_nonneg_right (sq_nonneg _))
  · have h1t : 1 ≤ t := (lt_of_not_ge ht1).le
    have hpow : t ^ γ ≤ t := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1t hγ.2
    have hlog : 0 ≤ Real.log t := Real.log_nonneg h1t
    have hlogt : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht).trans (by linarith)
    have hb : t ≤ max 1 M := htM.trans (le_max_right _ _)
    have hn : 0 ≤ t ^ γ := Real.rpow_nonneg ht.le _
    have hmul : Real.log t * t ^ γ ≤ (max 1 M) ^ 2 := by
      have h := mul_le_mul (hlogt.trans hb) (hpow.trans hb) hn
        (show 0 ≤ max 1 M by positivity)
      simpa only [pow_two] using h
    rw [abs_of_nonneg (mul_nonneg hlog hn)]
    exact hmul.trans (le_add_of_nonneg_left (by positivity))

theorem power_exponent_lipschitz {a M α t : ℝ}
    (ha : 0 < a) (hα : α ∈ Icc a 1) (ht : 0 ≤ t) (htM : t ≤ M) :
    |t ^ α - t| ≤ powerComparisonConstant a M * |α - 1| := by
  rcases ht.eq_or_lt with hzero | ht
  · subst t
    rw [Real.zero_rpow (ha.trans_le hα.1).ne', sub_zero, abs_zero]
    exact mul_nonneg (powerComparisonConstant_pos ha).le (abs_nonneg _)
  · have hderiv (γ : ℝ) : HasDerivAt (fun y : ℝ => t ^ y)
        (Real.log t * t ^ γ) γ := by
      simpa using (hasDerivAt_id γ).const_rpow ht
    have hf (γ : ℝ) (_h : γ ∈ Icc a 1) := (hderiv γ).differentiableAt
    have hb (γ : ℝ) (hγ : γ ∈ Icc a 1) :
        ‖deriv (fun y : ℝ => t ^ y) γ‖ ≤ powerComparisonConstant a M := by
      rw [(hderiv γ).deriv, Real.norm_eq_abs]
      exact exponent_derivative_bound ha ht htM hγ
    have h := Convex.norm_image_sub_le_of_norm_deriv_le hf hb (convex_Icc a 1)
      (show (1 : ℝ) ∈ Icc a 1 from ⟨hα.1.trans hα.2,le_rfl⟩) hα
    simpa only [Real.rpow_one, Real.norm_eq_abs] using h

end PlanarPDE

#print axioms PlanarPDE.power_exponent_lipschitz
