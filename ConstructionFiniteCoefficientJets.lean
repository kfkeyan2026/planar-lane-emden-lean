import ProjectionClassicalUniqueDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace RadialPower.MatchingGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual finite scalar multiples and sums preserve the true within jets,
with their norm controlled by the coefficient errors. -/
theorem finite_coefficient_within_jet_bound {N : ℕ} {S : Set E} {x : E}
    (huniq : UniqueDiffOn ℝ S) (hx : x ∈ S) (a : Fin N → ℝ)
    (f : Fin N → E → ℝ) (hf : ∀ i, ContDiffWithinAt ℝ 1 (f i) S x)
    {B : ℝ}
    (hbound : ∀ i n, n ≤ 1 → ‖iteratedFDerivWithin ℝ n (f i) S x‖ ≤ B) :
    ContDiffWithinAt ℝ 1 (fun y => ∑ i, a i*f i y) S x ∧
      ∀ n : ℕ, n ≤ 1 →
        ‖iteratedFDerivWithin ℝ n (fun y => ∑ i, a i*f i y) S x‖ ≤
          (∑ i, |a i|)*B := by
  have hc i : ContDiffWithinAt ℝ 1 (fun y => a i*f i y) S x :=
    contDiffWithinAt_const.mul (hf i)
  refine ⟨ContDiffWithinAt.sum (fun i _ => hc i),?_⟩
  intro n hn
  have hn' : (n : ℕ∞ω) ≤ 1 := by exact_mod_cast hn
  rw [iteratedFDerivWithin_fun_sum_apply huniq hx (fun i _ => (hc i).of_le hn')]
  calc
    _ ≤ ∑ i, ‖iteratedFDerivWithin ℝ n (fun y => a i*f i y) S x‖ := norm_sum_le _ _
    _ = ∑ i, |a i| * ‖iteratedFDerivWithin ℝ n (f i) S x‖ := by
      apply Finset.sum_congr rfl
      intro i _
      change ‖iteratedFDerivWithin ℝ n (a i • f i) S x‖ = _
      rw [iteratedFDerivWithin_const_smul_apply ((hf i).of_le hn') huniq hx]
      simp only [norm_smul,Real.norm_eq_abs]
    _ ≤ ∑ i, |a i| * B := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hbound i n hn) (abs_nonneg _))
    _ = (∑ i, |a i|)*B := (Finset.sum_mul ..).symm

end RadialPower.MatchingGreen
