import Mathlib

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory
open scoped Topology

namespace RadialPower.LinearInverse

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem weighted_blowup_integral_tendsto
    {Ω : Set E} (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0 < ρ)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (ξ : ℕ → E) (hi : ∀ n, Metric.ball (ξ n) ρ ⊆ Ω)
    {u : ℕ → E → ℝ} (hu : ∀ n, ContinuousOn (u n) Ω)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ n x, x ∈ Ω → |u n x| ≤ M)
    {U : E → ℝ}
    (hU : ∀ y, Tendsto (fun n => u n (ξ n + δ n • y)) atTop (𝓝 (U y)))
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ0 : χ 0 = 1)
    {B : ℝ} (hB : ∀ r, |χ r| ≤ B)
    {Q : E → ℝ} (hQ : Integrable Q) :
    Tendsto (fun n => ∫ y : E, χ (δ n * ‖y‖) * Q y *
      Ω.indicator (u n) (ξ n + δ n • y)) atTop
      (𝓝 (∫ y : E, Q y * U y)) := by
  classical
  have hzero : Continuous (fun _ : E => (0 : ℝ)) := continuous_const
  have hind : ∀ n, Measurable (Ω.indicator (u n)) := by
    intro n
    exact (hu n).measurable_piecewise continuousOn_const hΩ.measurableSet
  have haff : ∀ n, Continuous (fun y : E => ξ n + δ n • y) := by
    intro n
    exact continuous_const.add (continuous_id.const_smul (δ n))
  have hcut : ∀ n, Continuous (fun y : E => χ (δ n * ‖y‖)) := by
    intro n
    exact hχ.comp (continuous_const.mul continuous_norm)
  have hind_bound : ∀ n x, |Ω.indicator (u n) x| ≤ M := by
    intro n x
    by_cases hx : x ∈ Ω
    · simpa only [Set.indicator_of_mem hx] using hb n x hx
    · simpa only [Set.indicator_of_notMem hx, abs_zero] using hM
  have hB_nonneg : 0 ≤ B :=
    (abs_nonneg (χ 0)).trans (hB 0)
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun y : E => B * M * |Q y|) ?_ ?_ ?_ ?_
  · intro n
    exact ((hcut n).measurable.aestronglyMeasurable.mul
      hQ.aestronglyMeasurable).mul
      ((hind n).comp (haff n).measurable).aestronglyMeasurable
  · exact hQ.abs.const_mul (B * M)
  · intro n
    filter_upwards [] with y
    calc
      ‖χ (δ n * ‖y‖) * Q y *
          Ω.indicator (u n) (ξ n + δ n • y)‖ =
          |χ (δ n * ‖y‖)| * |Q y| *
            |Ω.indicator (u n) (ξ n + δ n • y)| := by
              simp only [Real.norm_eq_abs, abs_mul]
      _ ≤ (B * |Q y|) *
            |Ω.indicator (u n) (ξ n + δ n • y)| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hB _) (abs_nonneg _))
          (abs_nonneg _)
      _ ≤ (B * |Q y|) * M :=
        mul_le_mul_of_nonneg_left (hind_bound n _)
          (mul_nonneg hB_nonneg (abs_nonneg _))
      _ = B * M * |Q y| := by ring
  · filter_upwards [] with y
    have hy0 : Tendsto (fun n => δ n * ‖y‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using hδ0.mul_const ‖y‖
    have hsmall : ∀ᶠ n in atTop, δ n * ‖y‖ < ρ :=
      hy0.eventually (eventually_lt_nhds hρ)
    have hmem : ∀ᶠ n in atTop, ξ n + δ n • y ∈ Ω := by
      filter_upwards [hsmall] with n hn
      apply hi n
      simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos (hδ n)] using hn
    have hind_lim :
        Tendsto (fun n => Ω.indicator (u n) (ξ n + δ n • y))
          atTop (𝓝 (U y)) := by
      apply (hU y).congr'
      filter_upwards [hmem] with n hn
      simp only [Set.indicator_of_mem hn]
    have hχ_lim :
        Tendsto (fun n => χ (δ n * ‖y‖)) atTop (𝓝 (χ 0)) :=
      (hχ.tendsto 0).comp hy0
    simpa only [hχ0, one_mul] using
      (hχ_lim.mul
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => Q y) atTop (𝓝 (Q y)))).mul
        hind_lim

end RadialPower.LinearInverse
