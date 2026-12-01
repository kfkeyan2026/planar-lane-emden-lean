import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set
noncomputable section

namespace RadialPower.ProjectionCell

theorem physical_scale_ratio {p lam ell E : ℝ} (hell : |ell| ≤ E) :
    Real.exp (-E) * Real.exp (-(p * lam)) ≤ Real.exp (-(p * lam + ell)) ∧
    Real.exp (-(p * lam + ell)) ≤ Real.exp E * Real.exp (-(p * lam)) := by
  obtain ⟨hlower, hupper⟩ := abs_le.mp hell
  constructor
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith

theorem physical_scale_power_bound {p lam ell E a : ℝ}
    (hell : |ell| ≤ E) (ha : 0 ≤ a) :
    (Real.exp (-(p * lam + ell))) ^ a ≤
      Real.exp (a * E) * (Real.exp (-(p * lam))) ^ a := by
  obtain ⟨hlower, hupper⟩ := abs_le.mp hell
  rw [← Real.exp_mul (-(p * lam + ell)) a,
      ← Real.exp_mul (-(p * lam)) a,
      ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg ha (show 0 ≤ E + ell by linarith)]

theorem uniform_physical_scale_small {lam0 d E : ℝ}
    (hlam : 0 < lam0) (hd : 0 < d) :
    ∃ P : ℝ, 0 < P ∧ ∀ p lam ell : ℝ,
      P ≤ p → lam0 ≤ lam → |ell| ≤ E →
      0 < Real.exp (-(p * lam + ell)) ∧
        Real.exp (-(p * lam + ell)) ≤ d := by
  refine ⟨max 1 ((E - Real.log d) / lam0), ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  · intro p lam ell hp hlam' hell
    have hpone : (1 : ℝ) ≤ p :=
      le_trans (le_max_left _ _) hp
    have hpnonneg : 0 ≤ p := by linarith
    have hcut : (E - Real.log d) / lam0 ≤ p :=
      le_trans (le_max_right _ _) hp
    have hbase : E - Real.log d ≤ p * lam0 :=
      (div_le_iff₀ hlam).mp hcut
    have hproduct : p * lam0 ≤ p * lam :=
      mul_le_mul_of_nonneg_left hlam' hpnonneg
    obtain ⟨hlower, hupper⟩ := abs_le.mp hell
    refine ⟨Real.exp_pos _, ?_⟩
    calc
      Real.exp (-(p * lam + ell)) ≤ Real.exp (Real.log d) := by
        apply Real.exp_le_exp.mpr
        linarith
      _ = d := Real.exp_log hd

end RadialPower.ProjectionCell

#print axioms RadialPower.ProjectionCell.physical_scale_ratio
#print axioms RadialPower.ProjectionCell.physical_scale_power_bound
#print axioms RadialPower.ProjectionCell.uniform_physical_scale_small
