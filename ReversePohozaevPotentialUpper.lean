import ReversePohozaevKernelLower
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology

namespace RadialPower.ReversePohozaev

private theorem min_log_norm_eq_neg_negativeLogKernel (z : ℂ) :
    min (Real.log ‖z‖) 0 = -negativeLogKernel z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · have hzlt : ‖z‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hlog : Real.log ‖z‖ ≤ 0 := by
      by_cases hzero : ‖z‖ = 0
      · simp [hzero]
      · have hpos : 0 < ‖z‖ :=
          lt_of_le_of_ne (norm_nonneg z) (Ne.symm hzero)
        simpa only [Real.log_one] using
          Real.log_le_log hpos (le_of_lt hzlt)
    unfold negativeLogKernel
    rw [Set.indicator_of_mem hz, min_eq_left hlog,
      max_eq_left (neg_nonneg.mpr hlog)]
    exact (neg_neg _).symm
  · have hzone : 1 ≤ ‖z‖ := by
      have : ¬ ‖z‖ < 1 := by
        simpa only [Metric.mem_ball, dist_zero_right] using hz
      exact le_of_not_gt this
    have hlog : 0 ≤ Real.log ‖z‖ := Real.log_nonneg hzone
    unfold negativeLogKernel
    rw [Set.indicator_of_notMem hz, min_eq_right hlog, neg_zero]

/-- The integrated fixed-radius upper bound for the renormalized potential
of a nonnegative, bounded, continuous, integrable density. -/
theorem renormalizedLogPotential_upper_of_bounded
    {f : ℂ → ℝ} (hfc : Continuous f) (hfi : Integrable f)
    {M R : ℝ} (hM : 0 ≤ M)
    (hf_nonneg : ∀ y, 0 ≤ f y) (hf_le : ∀ y, f y ≤ M)
    (hR : 0 ≤ R) (x : ℂ) (hxR : 2 * (R + 1) ≤ ‖x‖) :
    let A := ∫ y : ℂ, f y
    let I := ∫ y in Metric.closedBall (0 : ℂ) R, f y
    renormalizedLogPotential f x ≤
      -(2 * I - A) / (2 * Real.pi) * Real.log (1 + ‖x‖) +
        (I * Real.log (4 * (1 + R)) +
          (A - I) * Real.log 2 +
          M * (∫ z : ℂ, negativeLogKernel z)) / (2 * Real.pi) := by
  dsimp only
  let s : Set ℂ := Metric.closedBall (0 : ℂ) R
  let A : ℝ := ∫ y : ℂ, f y
  let I : ℝ := ∫ y in s, f y
  let L : ℝ := Real.log (1 + ‖x‖)
  let B : ℝ := Real.log (4 * (1 + R))
  let K : ℝ := ∫ z : ℂ, negativeLogKernel z
  let g : ℂ → ℝ :=
    fun y => f y * (Real.log ‖x - y‖ - Real.log (1 + ‖y‖))
  let q : ℂ → ℝ := fun y => f y * negativeLogKernel (x - y)
  have hs : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
  have hg : Integrable g := integrable_renormalized_log_kernel hfc hfi x
  have hq : Integrable q :=
    integrable_mul_negativeLogKernel hfc hM hf_nonneg hf_le x
  have hq_nonneg : ∀ y, 0 ≤ q y := fun y =>
    mul_nonneg (hf_nonneg y) (negativeLogKernel_nonneg (x - y))
  have hmass :
      (∫ y in sᶜ, f y) = A - I := by
    have h := integral_add_compl hs hfi
    change I + (∫ y in sᶜ, f y) = A at h
    linarith
  have hinner :
      I * (L - B) ≤ ∫ y in s, g y := by
    have hpoint :
        ∀ᵐ y ∂(volume.restrict s),
          f y * (L - B) ≤ g y := by
      filter_upwards [ae_restrict_mem hs] with y hy
      have hyR : ‖y‖ ≤ R := by
        simpa only [s, Metric.mem_closedBall, dist_zero_right] using hy
      exact mul_le_mul_of_nonneg_left
        (renormalized_log_kernel_lower_of_bounded x y R hR hyR hxR)
        (hf_nonneg y)
    have h :=
      integral_mono_ae
        (hfi.integrableOn.mul_const (L - B))
        hg.integrableOn hpoint
    simpa only [integral_mul_const, I] using h
  have houter :
      (A - I) * (-L - Real.log 2) - (∫ y in sᶜ, q y) ≤
        ∫ y in sᶜ, g y := by
    have hpoint :
        ∀ᵐ y ∂(volume.restrict sᶜ),
          f y * (-L - Real.log 2) - q y ≤ g y := by
      exact Filter.Eventually.of_forall (fun y => by
        have h := renormalized_log_kernel_lower x y
        rw [min_log_norm_eq_neg_negativeLogKernel] at h
        have hm := mul_le_mul_of_nonneg_left h (hf_nonneg y)
        dsimp only [g, q, L]
        nlinarith [hm])
    have h :=
      integral_mono_ae
        ((hfi.integrableOn.mul_const (-L - Real.log 2)).sub
          hq.integrableOn)
        hg.integrableOn hpoint
    change
      (∫ y in sᶜ, f y * (-L - Real.log 2) - q y) ≤
        ∫ y in sᶜ, g y at h
    rw [integral_sub
      (hfi.integrableOn.mul_const (-L - Real.log 2))
      hq.integrableOn, integral_mul_const, hmass] at h
    exact h
  have hq_outer :
      (∫ y in sᶜ, q y) ≤ M * K := by
    have hsplit := integral_add_compl hs hq
    have hnonneg : 0 ≤ ∫ y in s, q y :=
      integral_nonneg (fun y => hq_nonneg y)
    have hglobal : (∫ y : ℂ, q y) ≤ M * K :=
      integral_mul_negativeLogKernel_le hfc hM hf_nonneg hf_le x
    linarith
  have hkernel :
      (2 * I - A) * L -
          (I * B + (A - I) * Real.log 2 + M * K) ≤
        ∫ y : ℂ, g y := by
    have hsplit := integral_add_compl hs hg
    nlinarith [hinner, houter, hq_outer]
  have hscale : -(2 * Real.pi)⁻¹ ≤ 0 :=
    neg_nonpos.mpr (inv_nonneg.mpr
      (mul_nonneg (by norm_num) Real.pi_pos.le))
  have hscaled := mul_le_mul_of_nonpos_left hkernel hscale
  change
    -(2 * Real.pi)⁻¹ * (∫ y : ℂ, g y) ≤
      -(2 * I - A) / (2 * Real.pi) * L +
        (I * B + (A - I) * Real.log 2 + M * K) / (2 * Real.pi)
  calc
    -(2 * Real.pi)⁻¹ * (∫ y : ℂ, g y) ≤
        -(2 * Real.pi)⁻¹ *
          ((2 * I - A) * L -
            (I * B + (A - I) * Real.log 2 + M * K)) := hscaled
    _ = -(2 * I - A) / (2 * Real.pi) * L +
        (I * B + (A - I) * Real.log 2 + M * K) / (2 * Real.pi) := by
      simp only [div_eq_mul_inv]
      ring

end RadialPower.ReversePohozaev
