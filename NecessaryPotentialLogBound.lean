import ReversePohozaevKernelLower
import ReversePohozaevRenormalizedKernelBound
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology

namespace RadialPower.ReversePohozaev

theorem polynomial_decay_log_moment {f : ℂ → ℝ} (hf : Continuous f)
    (hn : ∀ y, 0 ≤ f y) {A b : ℝ} (hA : 0 ≤ A) (hb : 2 < b)
    (hdec : ∀ y, f y ≤ A / (1 + ‖y‖) ^ b) :
    Integrable (fun y => f y * Real.log (1 + ‖y‖)) := by
  let t : ℝ := (b - 2) / 2
  let r : ℝ := b - t
  have ht : 0 < t := by
    dsimp [t]
    linarith
  have hr : 2 < r := by
    dsimp [r, t]
    linarith
  have hdim : (Module.finrank ℝ ℂ : ℝ) < r := by
    simpa using hr
  have hp : Integrable (fun y : ℂ => (1 + ‖y‖) ^ (-r)) :=
    integrable_one_add_norm hdim
  have hmajor :
      Integrable (fun y : ℂ => (A / t) * (1 + ‖y‖) ^ (-r)) :=
    hp.const_mul (A / t)
  have hc : Continuous (fun y : ℂ => f y * Real.log (1 + ‖y‖)) := by
    apply hf.mul
    exact (continuous_const.add continuous_norm).log
      (fun y => ne_of_gt (by positivity : 0 < (1 : ℝ) + ‖y‖))
  apply hmajor.mono' hc.aestronglyMeasurable
  filter_upwards [] with y
  have hpos : 0 < (1 : ℝ) + ‖y‖ := by positivity
  have hlog : 0 ≤ Real.log (1 + ‖y‖) :=
    Real.log_nonneg (by simp)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hn y) hlog)]
  calc
    f y * Real.log (1 + ‖y‖) ≤
        (A / (1 + ‖y‖) ^ b) * ((1 + ‖y‖) ^ t / t) :=
      mul_le_mul (hdec y)
        (Real.log_le_rpow_div (le_of_lt hpos) ht) hlog
        (div_nonneg hA (le_of_lt (Real.rpow_pos_of_pos hpos b)))
    _ = (A / t) * (1 + ‖y‖) ^ (-r) := by
      have hexp : -r = t - b := by
        dsimp [r]
        ring
      rw [hexp, Real.rpow_sub hpos]
      field_simp [ne_of_gt ht, ne_of_gt (Real.rpow_pos_of_pos hpos b)]

private theorem min_log_norm_eq_neg_negativeLogKernel (z : ℂ) :
    min (Real.log ‖z‖) 0 = -negativeLogKernel z := by
  by_cases hz : ‖z‖ < 1
  · have hm : z ∈ ball (0 : ℂ) 1 := by
      simpa [mem_ball, dist_zero_right] using hz
    have hl : Real.log ‖z‖ ≤ 0 :=
      Real.log_nonpos (norm_nonneg z) (le_of_lt hz)
    rw [negativeLogKernel, indicator_of_mem hm,
      min_eq_left hl, max_eq_left (by linarith : 0 ≤ -Real.log ‖z‖)]
    ring
  · have hm : z ∉ ball (0 : ℂ) 1 := by
      simpa [mem_ball, dist_zero_right] using hz
    have hl : 0 ≤ Real.log ‖z‖ :=
      Real.log_nonneg (le_of_not_gt hz)
    rw [negativeLogKernel, indicator_of_notMem hm, min_eq_right hl]
    simp

theorem renormalized_potential_log_correction_bounded {f : ℂ → ℝ}
    (hf : Continuous f) (hi : Integrable f) (hn : ∀ y, 0 ≤ f y)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ y, f y ≤ M)
    (hlog : Integrable (fun y => f y * Real.log (1 + ‖y‖))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ,
      |renormalizedLogPotential f x +
        ((∫ y, f y) / (2 * Real.pi)) * Real.log (1 + ‖x‖)| ≤ C := by
  let A : ℝ := ∫ y, f y
  let J : ℝ := ∫ y, f y * Real.log (1 + ‖y‖)
  let K : ℝ := ∫ z, negativeLogKernel z
  let B : ℝ := 2 * J + A * Real.log 2 + M * K
  have hA : 0 ≤ A := integral_nonneg hn
  have hJ : 0 ≤ J := by
    apply integral_nonneg
    intro y
    exact mul_nonneg (hn y) (Real.log_nonneg (by simp))
  have hK : 0 ≤ K := integral_nonneg negativeLogKernel_nonneg
  have hB : 0 ≤ B := by
    dsimp [B]
    exact add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) hJ)
        (mul_nonneg hA (Real.log_nonneg (by norm_num))))
      (mul_nonneg hM hK)
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  refine ⟨B / (2 * Real.pi), div_nonneg hB (le_of_lt hp), ?_⟩
  intro x
  let L : ℝ := Real.log (1 + ‖x‖)
  let G : ℝ :=
    ∫ y, f y * (Real.log ‖x - y‖ - Real.log (1 + ‖y‖))
  have hg := integrable_renormalized_log_kernel hf hi x
  have hnint := integrable_mul_negativeLogKernel hf hM hn hbound x
  have hu : G ≤ A * L := by
    have hh := integral_mono hg (hi.mul_const L) (fun y =>
      mul_le_mul_of_nonneg_left (renormalized_log_kernel_upper x y) (hn y))
    simpa only [integral_mul_const] using hh
  have h12 : Integrable (fun y : ℂ =>
      f y * L - 2 * (f y * Real.log (1 + ‖y‖))) := by
    convert! (hi.mul_const L).sub (hlog.const_mul 2) using 1
  have h123 : Integrable (fun y : ℂ =>
      f y * L - 2 * (f y * Real.log (1 + ‖y‖)) -
        f y * Real.log 2) := by
    convert! h12.sub (hi.mul_const (Real.log 2)) using 1
  have hlint : Integrable (fun y : ℂ =>
      f y * L - 2 * (f y * Real.log (1 + ‖y‖)) -
        f y * Real.log 2 - f y * negativeLogKernel (x - y)) := by
    convert! h123.sub hnint using 1
  have he12 :
      (∫ y : ℂ, f y * L - 2 * (f y * Real.log (1 + ‖y‖))) =
        (∫ y : ℂ, f y * L) -
          (∫ y : ℂ, 2 * (f y * Real.log (1 + ‖y‖))) := by
    simpa only [Pi.sub_apply] using
      integral_sub (hi.mul_const L) (hlog.const_mul 2)
  have he123 :
      (∫ y : ℂ, f y * L - 2 * (f y * Real.log (1 + ‖y‖)) -
        f y * Real.log 2) =
        (∫ y : ℂ, f y * L - 2 * (f y * Real.log (1 + ‖y‖))) -
          (∫ y : ℂ, f y * Real.log 2) := by
    simpa only [Pi.sub_apply] using
      integral_sub h12 (hi.mul_const (Real.log 2))
  have he1234 :
      (∫ y : ℂ, f y * L - 2 * (f y * Real.log (1 + ‖y‖)) -
        f y * Real.log 2 - f y * negativeLogKernel (x - y)) =
        (∫ y : ℂ, f y * L - 2 * (f y * Real.log (1 + ‖y‖)) -
          f y * Real.log 2) -
          (∫ y : ℂ, f y * negativeLogKernel (x - y)) := by
    simpa only [Pi.sub_apply] using integral_sub h123 hnint
  have hl :
      A * L - 2 * J - A * Real.log 2 -
        (∫ y, f y * negativeLogKernel (x - y)) ≤ G := by
    have hh := integral_mono hlint hg (fun y => by
      have hk := renormalized_log_kernel_lower y x
      rw [norm_sub_rev y x,
        min_log_norm_eq_neg_negativeLogKernel (x - y)] at hk
      have hk' :
          L - 2 * Real.log (1 + ‖y‖) - Real.log 2 -
              negativeLogKernel (x - y) ≤
            Real.log ‖x - y‖ - Real.log (1 + ‖y‖) := by
        dsimp [L]
        linarith
      have hm := mul_le_mul_of_nonneg_left hk' (hn y)
      nlinarith)
    rw [he1234, he123, he12] at hh
    simp only [integral_const_mul, integral_mul_const] at hh
    change A * L - 2 * J - A * Real.log 2 -
      (∫ y, f y * negativeLogKernel (x - y)) ≤ G at hh
    exact hh
  have hnle :
      (∫ y, f y * negativeLogKernel (x - y)) ≤ M * K :=
    integral_mul_negativeLogKernel_le hf hM hn hbound x
  have hl' : A * L - B ≤ G := by
    dsimp [B]
    linarith
  have hc :
      renormalizedLogPotential f x +
          ((∫ y, f y) / (2 * Real.pi)) * Real.log (1 + ‖x‖) =
        (A * L - G) / (2 * Real.pi) := by
    dsimp [renormalizedLogPotential, A, L, G]
    ring
  rw [hc, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hu) (le_of_lt hp))]
  exact (div_le_div_iff_of_pos_right hp).mpr (by linarith)

end RadialPower.ReversePohozaev
