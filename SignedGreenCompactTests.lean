import Mathlib

set_option autoImplicit false

noncomputable section

namespace RadialPower.SignedGreen

open Set Filter Metric
open scoped Topology

theorem uniform_on_compact_of_bounded_functionals
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℕ → E →L[ℝ] ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hL : ∀ n, ‖L n‖ ≤ C)
    (hweak : ∀ v : E, Tendsto (fun n => L n v) atTop (𝓝 0))
    {S : Set E} (hS : IsCompact S) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ v ∈ S, |L n v| < ε := by
  intro ε hε
  have hCp : 0 < C + 1 := by linarith
  have hr : 0 < ε / (2 * (C + 1)) :=
    div_pos hε (mul_pos (by norm_num) hCp)
  obtain ⟨t, _htS, ht, hcover⟩ := hS.finite_cover_balls hr
  let : Finite t := ht.to_subtype
  have hcenters : ∀ᶠ n in atTop, ∀ x : t, |L n x.val| < ε / 2 := by
    apply eventually_all.mpr
    intro x
    have hx := (hweak x.val).eventually
      (Metric.ball_mem_nhds (0 : ℝ) (half_pos hε))
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hx
  filter_upwards [hcenters] with n hn
  intro v hv
  obtain ⟨x, hxt, hvx⟩ := Set.mem_iUnion₂.mp (hcover hv)
  have hdist : ‖v - x‖ < ε / (2 * (C + 1)) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hvx
  have hdiff : |L n (v - x)| < ε / 2 := by
    calc
      |L n (v - x)| = ‖L n (v - x)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖L n‖ * ‖v - x‖ := (L n).le_opNorm _
      _ ≤ C * ‖v - x‖ :=
        mul_le_mul_of_nonneg_right (hL n) (norm_nonneg _)
      _ ≤ (C + 1) * ‖v - x‖ := by
        nlinarith [norm_nonneg (v - x)]
      _ < (C + 1) * (ε / (2 * (C + 1))) :=
        mul_lt_mul_of_pos_left hdist hCp
      _ = ε / 2 := by
        field_simp [ne_of_gt hCp]
  have hx : |L n x| < ε / 2 := hn ⟨x, hxt⟩
  calc
    |L n v| = |L n (v - x) + L n x| := by
      rw [map_sub, sub_add_cancel]
    _ ≤ |L n (v - x)| + |L n x| := abs_add_le _ _
    _ < ε := by linarith

end RadialPower.SignedGreen
