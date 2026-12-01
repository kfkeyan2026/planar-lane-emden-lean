import LinearSignedBlowupIntegral
import Mathlib.Topology.ContinuousMap.Bounded.Normed

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BoundedContinuousFunction
namespace RadialPower.LinearInverse

theorem moving_core_weighted_integral_tendsto
    {r : ℝ} (hr : 0 < r)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    {ξ : ℕ → GramPlane} {ξ₀ : GramPlane} (hξ : Tendsto ξ atTop (𝓝 ξ₀))
    {f : ℕ → GramPlane → ℝ}
    (hf : ∀ᶠ n in atTop, ContinuousOn (f n) (ball (ξ n) r))
    {F H : GramPlane → ℝ} (hH : Integrable H)
    (hbound : ∀ᶠ n in atTop, ∀ y : GramPlane,
      |(δ n)^2 * (ball (ξ n) r).indicator (f n) (ξ n + δ n • y)| ≤ H y)
    (hlim : ∀ y : GramPlane,
      Tendsto (fun n => (δ n)^2 * f n (ξ n + δ n • y)) atTop (𝓝 (F y)))
    (φ : GramPlane →ᵇ ℝ) :
    Tendsto (fun n => ∫ x in ball (ξ n) r, φ x * f n x)
      atTop (𝓝 (φ ξ₀ * ∫ y : GramPlane, F y)) := by
  classical
  let G : ℕ → GramPlane → ℝ := fun n y =>
    φ (ξ n + δ n • y) *
      ((δ n)^2 * (ball (ξ n) r).indicator (f n) (ξ n + δ n • y))

  have hsmall (y : GramPlane) :
      Tendsto (fun n => δ n • y) atTop (𝓝 (0 : GramPlane)) := by
    simpa only [zero_smul] using hδlim.smul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => y) atTop (𝓝 y))

  have hmem (y : GramPlane) :
      ∀ᶠ n in atTop, ξ n + δ n • y ∈ ball (ξ n) r := by
    filter_upwards [Metric.tendsto_nhds.mp (hsmall y) r hr] with n hn
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hn

  have hG_meas :
      ∀ᶠ n in atTop, AEStronglyMeasurable (G n) := by
    filter_upwards [hf] with n hn
    have hind : Measurable ((ball (ξ n) r).indicator (f n)) :=
      hn.measurable_piecewise continuousOn_const measurableSet_ball
    have haff : Continuous (fun y : GramPlane => ξ n + δ n • y) :=
      continuous_const.add (continuous_id.const_smul (δ n))
    have hmeas : Measurable (G n) :=
      (φ.continuous.comp haff).measurable.mul
        (measurable_const.mul (hind.comp haff.measurable))
    exact hmeas.aestronglyMeasurable

  have hG_bound :
      ∀ᶠ n in atTop, ∀ᵐ y : GramPlane, ‖G n y‖ ≤ ‖φ‖ * H y := by
    filter_upwards [hbound] with n hn
    apply Filter.Eventually.of_forall
    intro y
    dsimp only [G]
    rw [norm_mul]
    exact mul_le_mul (φ.norm_coe_le_norm _)
      (by simpa only [Real.norm_eq_abs] using hn y)
      (norm_nonneg _) (norm_nonneg _)

  have hG_lim :
      ∀ᵐ y : GramPlane,
        Tendsto (fun n => G n y) atTop (𝓝 (φ ξ₀ * F y)) := by
    apply Filter.Eventually.of_forall
    intro y
    have haff :
        Tendsto (fun n => ξ n + δ n • y) atTop (𝓝 ξ₀) := by
      simpa only [add_zero] using hξ.add (hsmall y)
    have hw :
        Tendsto (fun n => φ (ξ n + δ n • y)) atTop (𝓝 (φ ξ₀)) :=
      (φ.continuous.tendsto ξ₀).comp haff
    apply (hw.mul (hlim y)).congr'
    filter_upwards [hmem y] with n hn
    simp only [G, Set.indicator_of_mem hn]

  have hconv :
      Tendsto (fun n => ∫ y : GramPlane, G n y) atTop
        (𝓝 (∫ y : GramPlane, φ ξ₀ * F y)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun y => ‖φ‖ * H y) hG_meas hG_bound (hH.const_mul ‖φ‖) hG_lim

  have hEq (n : ℕ) :
      (∫ x in ball (ξ n) r, φ x * f n x) =
        ∫ y : GramPlane, G n y := by
    calc
      (∫ x in ball (ξ n) r, φ x * f n x) =
          ∫ x : GramPlane,
            (ball (ξ n) r).indicator (fun x => φ x * f n x) x := by
        rw [integral_indicator measurableSet_ball]
      _ = (δ n)^2 * (∫ y : GramPlane,
          (ball (ξ n) r).indicator (fun x => φ x * f n x)
            (ξ n + δ n • y)) :=
        plane_integral_affine_scale _ (hδ n) (ξ n)
      _ = ∫ y : GramPlane, G n y := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro y
        by_cases hy : ξ n + δ n • y ∈ ball (ξ n) r
        · simp only [G, Set.indicator_of_mem hy]
          ring
        · simp only [G, Set.indicator_of_notMem hy, mul_zero]

  rw [integral_const_mul] at hconv
  exact hconv.congr' (Filter.Eventually.of_forall fun n => (hEq n).symm)

end RadialPower.LinearInverse
