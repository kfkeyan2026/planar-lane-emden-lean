import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace RadialPower.ReversePohozaev

/-- Four actual traces: normal w, normal z, tangent w, tangent z.
No integral convergence is assumed; derive it from uniform trace convergence. -/
theorem cross_flux_integral_limit (r K : ℝ) (hK : 0 ≤ K)
    (F : ℕ → Fin 4 → ℝ → ℝ) (f : Fin 4 → ℝ → ℝ)
    (hc : ∀ n j, ContinuousOn (F n j) (Icc (-Real.pi) Real.pi))
    (hbound : ∀ j t, t ∈ Icc (-Real.pi) Real.pi → |f j t| ≤ K)
    (hlim : ∀ ε > 0, ∀ᶠ n in atTop, ∀ j t,
      t ∈ Icc (-Real.pi) Real.pi → |F n j t - f j t| < ε) :
    Tendsto (fun n => ∫ t in -Real.pi..Real.pi,
      r ^ 2 * (F n 0 t * F n 1 t - F n 2 t * F n 3 t)) atTop
      (𝓝 (∫ t in -Real.pi..Real.pi,
        r ^ 2 * (f 0 t * f 1 t - f 2 t * f 3 t))) := by
  have hpi : -Real.pi ≤ Real.pi := by
    linarith [Real.pi_pos]
  have hmem : ∀ t, t ∈ Set.uIoc (-Real.pi) Real.pi →
      t ∈ Icc (-Real.pi) Real.pi := by
    intro t ht
    rw [Set.uIoc_of_le hpi] at ht
    exact ⟨le_of_lt ht.1, ht.2⟩
  have hpoint : ∀ j t, t ∈ Icc (-Real.pi) Real.pi →
      Tendsto (fun n => F n j t) atTop (𝓝 (f j t)) := by
    intro j t ht
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hlim ε hε] with n hn
    simpa only [Real.dist_eq] using hn j t ht
  have hunit : ∀ᶠ n in atTop, ∀ j t,
      t ∈ Icc (-Real.pi) Real.pi → |F n j t| ≤ K + 1 := by
    filter_upwards [hlim 1 zero_lt_one] with n hn
    intro j t ht
    have hclose := hn j t ht
    have hf := hbound j t ht
    calc
      |F n j t| = |(F n j t - f j t) + f j t| := by
        congr 1
        ring
      _ ≤ |F n j t - f j t| + |f j t| := abs_add_le _ _
      _ ≤ K + 1 := by linarith
  have hmeas : ∀ᶠ n in atTop,
      AEStronglyMeasurable
        (fun t => r ^ 2 *
          (F n 0 t * F n 1 t - F n 2 t * F n 3 t))
        (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := by
    apply Filter.Eventually.of_forall
    intro n
    have hcont : ContinuousOn
        (fun t => r ^ 2 *
          (F n 0 t * F n 1 t - F n 2 t * F n 3 t))
        (uIcc (-Real.pi) Real.pi) := by
      rw [Set.uIcc_of_le hpi]
      exact continuousOn_const.mul
        (((hc n 0).mul (hc n 1)).sub ((hc n 2).mul (hc n 3)))
    have hint : IntervalIntegrable
        (fun t => r ^ 2 *
          (F n 0 t * F n 1 t - F n 2 t * F n 3 t))
        volume (-Real.pi) Real.pi := hcont.intervalIntegrable
    rw [Set.uIoc_of_le hpi]
    exact hint.1.aestronglyMeasurable
  have hdom : ∀ᶠ n in atTop, ∀ᵐ t ∂volume,
      t ∈ Set.uIoc (-Real.pi) Real.pi →
        ‖r ^ 2 * (F n 0 t * F n 1 t - F n 2 t * F n 3 t)‖
          ≤ r ^ 2 * (2 * (K + 1) ^ 2) := by
    filter_upwards [hunit] with n hn
    apply Filter.Eventually.of_forall
    intro t ht
    have ht' := hmem t ht
    have h01 : |F n 0 t * F n 1 t| ≤ (K + 1) ^ 2 := by
      rw [abs_mul, pow_two]
      exact mul_le_mul (hn 0 t ht') (hn 1 t ht')
        (abs_nonneg _) (by linarith)
    have h23 : |F n 2 t * F n 3 t| ≤ (K + 1) ^ 2 := by
      rw [abs_mul, pow_two]
      exact mul_le_mul (hn 2 t ht') (hn 3 t ht')
        (abs_nonneg _) (by linarith)
    have hcross :
        |F n 0 t * F n 1 t - F n 2 t * F n 3 t|
          ≤ 2 * (K + 1) ^ 2 := by
      calc
        _ ≤ |F n 0 t * F n 1 t| + |F n 2 t * F n 3 t| :=
          abs_sub _ _
        _ ≤ 2 * (K + 1) ^ 2 := by linarith
    simpa only [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sq_nonneg r)] using
      mul_le_mul_of_nonneg_left hcross (sq_nonneg r)
  have hflux : ∀ᵐ t ∂volume, t ∈ Set.uIoc (-Real.pi) Real.pi →
      Tendsto
        (fun n => r ^ 2 *
          (F n 0 t * F n 1 t - F n 2 t * F n 3 t))
        atTop
        (𝓝 (r ^ 2 * (f 0 t * f 1 t - f 2 t * f 3 t))) := by
    apply Filter.Eventually.of_forall
    intro t ht
    have ht' := hmem t ht
    exact tendsto_const_nhds.mul
      (((hpoint 0 t ht').mul (hpoint 1 t ht')).sub
        ((hpoint 2 t ht').mul (hpoint 3 t ht')))
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ => r ^ 2 * (2 * (K + 1) ^ 2))
    hmeas hdom intervalIntegrable_const hflux

end RadialPower.ReversePohozaev
