import FiniteTailPowerKernel
import Mathlib

set_option autoImplicit false

open Set MeasureTheory

noncomputable section

namespace RadialPower.ProjectedLinear

private theorem core_log_continuous {m : ℝ} :
    ContinuousOn (fun r : ℝ => (1 + |Real.log r|) * r * (1 + r)^(-m))
      (Ioi 0) := by
  apply ((continuousOn_const.add
    (continuousOn_id.log (fun r hr => ne_of_gt hr)).abs).mul
    continuousOn_id).mul
  exact (continuousOn_const.add continuousOn_id).rpow_const
    (fun r hr => Or.inl (by
      change 0 < r at hr
      linarith : (1 : ℝ) + r ≠ 0))

private theorem core_log_tail_majorant {m R r : ℝ}
    (hm : 2 < m) (hR : 1 ≤ R) (hr : R < r) :
    (1 + |Real.log r|) * r * (1 + r)^(-m) ≤
      (1 + Real.log R) * r^(1 - m) +
        r * Real.log (r / R) * r^(-m) := by
  have hR0 : 0 < R := by linarith
  have hr0 : 0 < r := by linarith
  have hlr : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hp : (1 + r)^(-m) ≤ r^(-m) :=
    Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by linarith)
  have hlog : Real.log r = Real.log R + Real.log (r / R) := by
    rw [Real.log_div hr0.ne' hR0.ne']
    ring
  have hpow : r^(1 - m) = r * r^(-m) := by
    rw [show 1 - m = 1 + (-m) by ring, Real.rpow_add hr0,
      Real.rpow_one]
  rw [abs_of_nonneg hlr]
  calc
    (1 + Real.log r) * r * (1 + r)^(-m) ≤
        (1 + Real.log r) * r * r^(-m) :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg (by positivity) hr0.le)
    _ = (1 + Real.log R) * r^(1 - m) +
        r * Real.log (r / R) * r^(-m) := by
      rw [hlog, hpow]
      ring

theorem core_log_decay_tail {m : ℝ} (hm : 2 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      IntegrableOn (fun r : ℝ => (1 + |Real.log r|) * r * (1+r)^(-m))
        (Ioi R) ∧
      (∫ r in Ioi R, (1 + |Real.log r|) * r * (1+r)^(-m)) ≤
        C * R^(2-m) * (1+Real.log R) := by
  obtain ⟨D, hD, htail⟩ :=
    RadialShooting.tail_log_power_integral_bound hm
  have hm0 : 0 < m - 2 := by linarith
  refine ⟨1 / (m - 2) + D, by positivity, ?_⟩
  intro R hR
  have hR0 : 0 < R := by linarith
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hexp : 1 - m < -1 := by linarith
  obtain ⟨hiLog, hboundLog⟩ := htail R hR0
  have hiPow : IntegrableOn (fun r : ℝ => r^(1 - m)) (Ioi R) :=
    integrableOn_Ioi_rpow_of_lt hexp hR0
  have hiMajor :
      IntegrableOn (fun r : ℝ =>
        (1 + Real.log R) * r^(1 - m) +
          r * Real.log (r / R) * r^(-m)) (Ioi R) :=
    (hiPow.const_mul (1 + Real.log R)).add hiLog
  have hcont :
      ContinuousOn (fun r : ℝ =>
        (1 + |Real.log r|) * r * (1 + r)^(-m)) (Ioi R) :=
    core_log_continuous.mono (by
      intro r hr
      exact hR0.trans hr)
  have hi :
      IntegrableOn (fun r : ℝ =>
        (1 + |Real.log r|) * r * (1 + r)^(-m)) (Ioi R) := by
    apply hiMajor.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hR0.trans hr
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (mul_nonneg (by positivity) hr0.le)
        (Real.rpow_nonneg (by linarith) _))]
    exact core_log_tail_majorant hm hR hr
  refine ⟨hi, ?_⟩
  have hpowIntegral :
      (∫ r in Ioi R, r^(1 - m)) = R^(2 - m) / (m - 2) := by
    rw [integral_Ioi_rpow_of_lt hexp hR0]
    rw [show 1 - m + 1 = 2 - m by ring]
    have hden : 2 - m = -(m - 2) := by ring
    rw [hden]
    simp only [div_neg, neg_div, neg_neg]
  calc
    (∫ r in Ioi R, (1 + |Real.log r|) * r * (1 + r)^(-m)) ≤
        ∫ r in Ioi R,
          (1 + Real.log R) * r^(1 - m) +
            r * Real.log (r / R) * r^(-m) := by
      apply integral_mono_ae hi hiMajor
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact core_log_tail_majorant hm hR hr
    _ = (1 + Real.log R) * (R^(2 - m) / (m - 2)) +
        ∫ r in Ioi R, r * Real.log (r / R) * r^(-m) := by
      rw [integral_add (hiPow.const_mul (1 + Real.log R)) hiLog,
        integral_const_mul, hpowIntegral]
    _ ≤ (1 + Real.log R) * (R^(2 - m) / (m - 2)) +
        D * R^(2 - m) := add_le_add le_rfl hboundLog
    _ ≤ (1 / (m - 2) + D) * R^(2 - m) * (1 + Real.log R) := by
      have hp : 0 ≤ R^(2 - m) := Real.rpow_nonneg hR0.le _
      have hh : 0 ≤ D * R^(2 - m) * Real.log R :=
        mul_nonneg (mul_nonneg hD.le hp) hlogR
      calc
        (1 + Real.log R) * (R^(2 - m) / (m - 2)) +
            D * R^(2 - m) ≤
            ((1 + Real.log R) * (R^(2 - m) / (m - 2)) +
              D * R^(2 - m)) + D * R^(2 - m) * Real.log R :=
          le_add_of_nonneg_right hh
        _ = (1 / (m - 2) + D) * R^(2 - m) * (1 + Real.log R) := by
          ring

private theorem core_log_near_zero_bound {m r : ℝ}
    (hm : 2 < m) (hr : 0 < r) (hr1 : r ≤ 1) :
    (1 + |Real.log r|) * r * (1 + r)^(-m) ≤ 2 := by
  have hlog : Real.log r ≤ 0 := Real.log_nonpos hr.le hr1
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at hinv
  have hmul := mul_le_mul_of_nonneg_left hinv hr.le
  have hrl : r * |Real.log r| ≤ 1 := by
    rw [abs_of_nonpos hlog]
    have he : r * (r⁻¹ - 1) = 1 - r := by
      rw [mul_sub, mul_inv_cancel₀ hr.ne', mul_one]
    rw [he] at hmul
    linarith
  have hp : (1 + r)^(-m) ≤ 1 := by
    have hh := Real.rpow_le_rpow_of_nonpos
      (show (0 : ℝ) < 1 by norm_num)
      (show (1 : ℝ) ≤ 1 + r by linarith)
      (show -m ≤ 0 by linarith)
    simpa using hh
  calc
    (1 + |Real.log r|) * r * (1 + r)^(-m) ≤
        (1 + |Real.log r|) * r * 1 :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg (by positivity) hr.le)
    _ ≤ 2 := by nlinarith

theorem core_log_decay_integrable {m : ℝ} (hm : 2 < m) :
    IntegrableOn (fun r : ℝ => (1 + |Real.log r|) * r * (1+r)^(-m))
      (Ioi 0) := by
  obtain ⟨C, hC, htail⟩ := core_log_decay_tail hm
  have hiTail := (htail 1 le_rfl).1
  have hiConst : IntegrableOn (fun _ : ℝ => (2 : ℝ)) (Ioc 0 1) :=
    (continuousOn_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hcont :
      ContinuousOn (fun r : ℝ =>
        (1 + |Real.log r|) * r * (1 + r)^(-m)) (Ioc 0 1) :=
    core_log_continuous.mono (fun r hr => hr.1)
  have hiNear :
      IntegrableOn (fun r : ℝ =>
        (1 + |Real.log r|) * r * (1 + r)^(-m)) (Ioc 0 1) := by
    apply hiConst.mono' (hcont.aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (mul_nonneg (by positivity) hr.1.le)
        (Real.rpow_nonneg (by linarith [hr.1]) _))]
    exact core_log_near_zero_bound hm hr.1 hr.2
  have hset : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext r
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (⟨hr, _⟩ | hr)
      · exact hr
      · linarith
    · intro hr
      by_cases h : r ≤ 1
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr (lt_of_not_ge h)
  rw [← hset]
  exact hiNear.union hiTail

end RadialPower.ProjectedLinear
