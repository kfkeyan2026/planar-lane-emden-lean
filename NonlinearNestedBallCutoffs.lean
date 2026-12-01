import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section

open Set Metric
open scoped ContDiff

namespace RadialPower.NonlinearFixedPoint

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem exists_nested_smooth_ball_cutoffs (c : E) {R : ℝ} (hR : 0 < R) :
  ∃ η : ℕ → E → ℝ,
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) (η n)) ∧
    (∀ n, HasCompactSupport (η n)) ∧
    (∀ n x, η n x ∈ Icc (0 : ℝ) 1) ∧
    (∀ n, tsupport (η n) ⊆ ball c (R / (2 : ℝ)^n)) ∧
    (∀ n, EqOn (η n) (fun _ => 1) (closedBall c (R / (2 : ℝ)^(n+1)))) ∧
    (∀ n, EqOn (η n) (fun _ => 1) (tsupport (η (n+1)))) := by
  have hp (n : ℕ) : 0 < (2 : ℝ) ^ n := by
    positivity
  have hpos (n : ℕ) : 0 < R / (2 : ℝ) ^ (n + 1) :=
    div_pos hR (hp (n + 1))
  have hlt (n : ℕ) :
      R / (2 : ℝ) ^ (n + 1) <
        3 * R / (2 : ℝ) ^ (n + 2) := by
    rw [div_lt_div_iff₀ (hp (n + 1)) (hp (n + 2))]
    simp only [pow_succ]
    nlinarith [mul_pos hR (hp n)]
  have houter (n : ℕ) :
      3 * R / (2 : ℝ) ^ (n + 2) < R / (2 : ℝ) ^ n := by
    rw [div_lt_div_iff₀ (hp (n + 2)) (hp n)]
    simp only [pow_succ]
    nlinarith [mul_pos hR (hp n)]
  have hnext (n : ℕ) :
      3 * R / (2 : ℝ) ^ ((n + 1) + 2) <
        R / (2 : ℝ) ^ (n + 1) := by
    rw [div_lt_div_iff₀ (hp ((n + 1) + 2)) (hp (n + 1))]
    simp only [pow_succ]
    nlinarith [mul_pos hR (hp n)]
  let β : ℕ → ContDiffBump c := fun n =>
    ⟨R / (2 : ℝ) ^ (n + 1),
      3 * R / (2 : ℝ) ^ (n + 2), hpos n, hlt n⟩
  let η : ℕ → E → ℝ := fun n => (β n : E → ℝ)
  refine ⟨η, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (β n).contDiff
  · intro n
    exact (β n).hasCompactSupport
  · intro n x
    exact ⟨(β n).nonneg, (β n).le_one⟩
  · intro n
    change tsupport (β n : E → ℝ) ⊆ ball c (R / (2 : ℝ) ^ n)
    rw [(β n).tsupport_eq]
    exact Metric.closedBall_subset_ball (houter n)
  · intro n x hx
    change (β n) x = 1
    exact (β n).one_of_mem_closedBall hx
  · intro n x hx
    change (β n) x = 1
    apply (β n).one_of_mem_closedBall
    change x ∈ tsupport (β (n + 1) : E → ℝ) at hx
    rw [(β (n + 1)).tsupport_eq] at hx
    change dist x c ≤ 3 * R / (2 : ℝ) ^ ((n + 1) + 2) at hx
    change dist x c ≤ R / (2 : ℝ) ^ (n + 1)
    exact le_trans hx (le_of_lt (hnext n))

end RadialPower.NonlinearFixedPoint
