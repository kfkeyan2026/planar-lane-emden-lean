import LargeRatioCorrectorLogUpper

set_option autoImplicit false
set_option maxHeartbeats 10000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace RadialShooting.LargeRatioCorrector

theorem negative_volterra_quartic_tail
    {w f : ℝ → ℝ} {K : ℝ} (_hK : 0 ≤ K)
    (hfi : IntegrableOn (fun t => t * f t) (Ioi 0))
    (hji : IntegrableOn (fun t => t * Real.log t * f t) (Ioi 0))
    (hfn : ∀ t > 0, 0 ≤ f t)
    (hfb : ∀ t ≥ 1, f t ≤ K / t ^ 4)
    (hvolterra :
      ∀ r > 0,
        w r = w 0 - (∫ t in 0..r, t * Real.log (r / t) * f t))
    {r : ℝ} (hr : 1 ≤ r) :
    |w r + (∫ t in Ioi (0 : ℝ), t * f t) * Real.log r -
      (w 0 + (∫ t in Ioi (0 : ℝ), t * Real.log t * f t))| ≤
      K / r ^ 2 := by
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hFi : IntervalIntegrable (fun t => t * f t) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrpos.le]
    exact hfi.mono_set (fun t ht => ht.1)
  have hJi :
      IntervalIntegrable (fun t => t * Real.log t * f t) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrpos.le]
    exact hji.mono_set (fun t ht => ht.1)
  have hFt := hfi.mono_set (Ioi_subset_Ioi hrpos.le)
  have hJt := hji.mono_set (Ioi_subset_Ioi hrpos.le)
  have hFeq :
      (∫ t in Ioi 0, t * f t) =
        (∫ t in 0..r, t * f t) + (∫ t in Ioi r, t * f t) :=
    (intervalIntegral.integral_interval_add_Ioi hfi hFt).symm
  have hJeq :
      (∫ t in Ioi 0, t * Real.log t * f t) =
        (∫ t in 0..r, t * Real.log t * f t) +
          (∫ t in Ioi r, t * Real.log t * f t) :=
    (intervalIntegral.integral_interval_add_Ioi hji hJt).symm
  have hkernel :
      (∫ t in 0..r, t * Real.log (r / t) * f t) =
        Real.log r * (∫ t in 0..r, t * f t) -
          (∫ t in 0..r, t * Real.log t * f t) := by
    calc
      _ = (∫ t in 0..r,
          (Real.log r * (t * f t) - t * Real.log t * f t)) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hrpos.le
        intro t ht
        dsimp only
        rw [Real.log_div hrpos.ne' ht.1.ne']
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub (hFi.const_mul _) hJi,
          intervalIntegral.integral_const_mul]
  let g : ℝ → ℝ :=
    fun t => t * Real.log t * f t - Real.log r * (t * f t)
  have hgi : IntegrableOn g (Ioi r) :=
    hJt.sub (hFt.const_mul _)
  have hgeq :
      (∫ t in Ioi r, g t) =
        (∫ t in Ioi r, t * Real.log t * f t) -
          Real.log r * (∫ t in Ioi r, t * f t) := by
    change
      (∫ t in Ioi r,
        t * Real.log t * f t - Real.log r * (t * f t)) = _
    rw [integral_sub hJt (hFt.const_mul _), integral_const_mul]
  have hg_nonneg : ∀ t ∈ Ioi r, 0 ≤ g t := by
    intro t ht
    have htpos : 0 < t := lt_trans hrpos ht
    have hl : Real.log r ≤ Real.log t :=
      Real.log_le_log hrpos ht.le
    dsimp [g]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl)
      (mul_nonneg htpos.le (hfn t htpos))]
  have htail_nonneg : 0 ≤ ∫ t in Ioi r, g t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hg_nonneg t ht
  have herror :
      w r + (∫ t in Ioi (0 : ℝ), t * f t) * Real.log r -
          (w 0 + (∫ t in Ioi (0 : ℝ), t * Real.log t * f t)) =
        -(∫ t in Ioi r, g t) := by
    rw [hvolterra r hrpos, hkernel, hFeq, hJeq, hgeq]
    ring
  have hpow :
      (∫ t in Ioi r, t ^ (-2 : ℝ)) = 1 / r := by
    convert
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hrpos
      using 1
    norm_num [Real.rpow_neg_one]
  have hpowi :
      IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi r) := by
    by_contra h
    have hz :
        (∫ t in Ioi r, t ^ (-2 : ℝ)) = 0 :=
      integral_undef h
    rw [hpow] at hz
    exact (ne_of_gt (div_pos zero_lt_one hrpos)) hz
  have hpoint :
      ∀ t ∈ Ioi r, g t ≤ (K / r) * t ^ (-2 : ℝ) := by
    intro t ht
    have htpos : 0 < t := lt_trans hrpos ht
    have htone : 1 ≤ t := le_trans hr ht.le
    have hlog :
        Real.log (t / r) ≤ t / r := by
      have h := Real.log_le_sub_one_of_pos (div_pos htpos hrpos)
      linarith
    have hg :
        g t = t * Real.log (t / r) * f t := by
      dsimp [g]
      rw [Real.log_div htpos.ne' hrpos.ne']
      ring
    have hpower :
        t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num,
        Real.rpow_neg htpos.le, Real.rpow_two]
    calc
      g t = t * Real.log (t / r) * f t := hg
      _ ≤ t * (t / r) * f t := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog htpos.le) (hfn t htpos)
      _ ≤ t * (t / r) * (K / t ^ 4) :=
        mul_le_mul_of_nonneg_left (hfb t htone)
          (mul_nonneg htpos.le (div_nonneg htpos.le hrpos.le))
      _ = (K / r) * t ^ (-2 : ℝ) := by
        rw [hpower]
        field_simp
  have htail_bound :
      (∫ t in Ioi r, g t) ≤ K / r ^ 2 := by
    calc
      (∫ t in Ioi r, g t) ≤
          ∫ t in Ioi r, (K / r) * t ^ (-2 : ℝ) := by
        apply integral_mono_ae hgi (hpowi.const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact hpoint t ht
      _ = (K / r) * (1 / r) := by
        rw [integral_const_mul, hpow]
      _ = K / r ^ 2 := by
        ring
  rw [herror, abs_neg, abs_of_nonneg htail_nonneg]
  exact htail_bound

end RadialShooting.LargeRatioCorrector
