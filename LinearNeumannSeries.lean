import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace RadialPower.ProjectedLinear

open Filter
open scoped Topology

variable {Y : Type*}
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

noncomputable def neumannSeries (T : Y →L[ℝ] Y) (G : Y) : Y :=
  ∑' k : ℕ, (T ^ k) G

omit [CompleteSpace Y] in
private theorem neumann_term_norm_le (T : Y →L[ℝ] Y) (G : Y) (k : ℕ) :
    ‖(T ^ k) G‖ ≤ ‖T‖ ^ k * ‖G‖ := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      simp only [pow_succ', mul_apply_eq_comp]
      calc
        ‖T ((T ^ k) G)‖ ≤ ‖T‖ * ‖(T ^ k) G‖ := T.le_opNorm _
        _ ≤ ‖T‖ * (‖T‖ ^ k * ‖G‖) :=
          mul_le_mul_of_nonneg_left ih (norm_nonneg T)
        _ = ‖T‖ * ‖T‖ ^ k * ‖G‖ := by ring

theorem neumann_terms_summable {T : Y →L[ℝ] Y}
    (hT : ‖T‖ < 1) (G : Y) :
    Summable (fun k : ℕ => (T ^ k) G) := by
  have hg : Summable (fun k : ℕ => ‖T‖ ^ k * ‖G‖) :=
    (summable_geometric_of_lt_one (norm_nonneg T) hT).mul_right ‖G‖
  exact hg.of_norm_bounded (neumann_term_norm_le T G)

theorem neumannSeries_eq {T : Y →L[ℝ] Y}
    (hT : ‖T‖ < 1) (G : Y) :
    neumannSeries T G = G + T (neumannSeries T G) := by
  have hs := neumann_terms_summable hT G
  have hshift :
      (∑' k : ℕ, (T ^ (k + 1)) G) = T (neumannSeries T G) := by
    calc
      (∑' k : ℕ, (T ^ (k + 1)) G) =
          ∑' k : ℕ, T ((T ^ k) G) := by
            simp only [pow_succ', mul_apply_eq_comp]
      _ = T (neumannSeries T G) := (T.map_tsum hs).symm
  calc
    neumannSeries T G = (T ^ 0) G + ∑' k : ℕ, (T ^ (k + 1)) G :=
      hs.tsum_eq_zero_add
    _ = G + T (neumannSeries T G) := by
      rw [hshift]
      simp

theorem neumannSeries_unique {T : Y →L[ℝ] Y}
    (hT : ‖T‖ < 1) {F G : Y} (hF : F = G + T F) :
    F = neumannSeries T G := by
  have hS := neumannSeries_eq hT G
  have hd : F - neumannSeries T G = T (F - neumannSeries T G) := by
    calc
      F - neumannSeries T G =
          (G + T F) - (G + T (neumannSeries T G)) :=
        congrArg₂ (fun x y : Y => x - y) hF hS
      _ = T F - T (neumannSeries T G) := by abel
      _ = T (F - neumannSeries T G) := (T.map_sub _ _).symm
  have hn :
      ‖F - neumannSeries T G‖ ≤ ‖T‖ * ‖F - neumannSeries T G‖ := by
    calc
      ‖F - neumannSeries T G‖ = ‖T (F - neumannSeries T G)‖ :=
        congrArg norm hd
      _ ≤ ‖T‖ * ‖F - neumannSeries T G‖ := T.le_opNorm _
  have hz : ‖F - neumannSeries T G‖ = 0 := by
    have hnonneg := norm_nonneg (F - neumannSeries T G)
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

omit [CompleteSpace Y] in
theorem neumannSeries_norm_le {T : Y →L[ℝ] Y}
    (hT : ‖T‖ < 1) (G : Y) :
    ‖neumannSeries T G‖ ≤ ‖G‖ / (1 - ‖T‖) := by
  have hg :
      HasSum (fun k : ℕ => ‖T‖ ^ k * ‖G‖)
        ((1 - ‖T‖)⁻¹ * ‖G‖) :=
    (hasSum_geometric_of_lt_one (norm_nonneg T) hT).mul_right ‖G‖
  calc
    ‖neumannSeries T G‖ ≤ (1 - ‖T‖)⁻¹ * ‖G‖ :=
      tsum_of_norm_bounded hg (neumann_term_norm_le T G)
    _ = ‖G‖ / (1 - ‖T‖) := by
      rw [div_eq_mul_inv, mul_comm]

theorem neumannSeries_partial_sums {T : Y →L[ℝ] Y}
    (hT : ‖T‖ < 1) (G : Y) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (T ^ k) G)
      atTop (𝓝 (neumannSeries T G)) :=
  (neumann_terms_summable hT G).hasSum.tendsto_sum_nat

end RadialPower.ProjectedLinear
