import LargeRatioCorrectorProfileTail

set_option autoImplicit false
set_option maxHeartbeats 12000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace RadialShooting.LargeRatioCorrector

theorem power_log_tail_moments {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun r : ℝ => r ^ (-1-m)) (Ioi 1) ∧
    IntegrableOn (fun r : ℝ => Real.log r * r ^ (-1-m)) (Ioi 1) ∧
    (∫ r in Ioi (1 : ℝ), r ^ (-1-m)) = 1/m ∧
    (∫ r in Ioi (1 : ℝ), Real.log r * r ^ (-1-m)) = 1/m^2 := by
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hp :
      IntegrableOn (fun r : ℝ => r ^ (-1-m)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  let F : ℝ → ℝ := fun r =>
    -(Real.log r * r ^ (-m) / m + r ^ (-m) / m ^ 2)
  have hd :
      ∀ r ∈ Ici (1 : ℝ),
        HasDerivAt F (Real.log r * r ^ (-1-m)) r := by
    intro r hr
    have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
    have hr0 : r ≠ 0 := ne_of_gt hrpos
    have hpow : r ^ (-m) = r ^ (-m - 1) * r := by
      calc
        r ^ (-m) = r ^ ((-m - 1) + 1) := by
          congr 1
          ring
        _ = r ^ (-m - 1) * r ^ (1 : ℝ) :=
          Real.rpow_add hrpos _ _
        _ = r ^ (-m - 1) * r := by rw [Real.rpow_one]
    have hpower :
        HasDerivAt (fun t : ℝ => t ^ (-m))
          ((-m) * r ^ (-m - 1)) r :=
      Real.hasDerivAt_rpow_const (p := -m) (Or.inl hr0)
    have hder :
        HasDerivAt F
          (-((r⁻¹ * r ^ (-m) +
                Real.log r * ((-m) * r ^ (-m - 1))) / m +
              ((-m) * r ^ (-m - 1)) / m ^ 2)) r := by
      exact
        (((Real.hasDerivAt_log hr0).mul hpower).div_const m |>.add
          (hpower.div_const (m ^ 2))).neg
    convert hder using 1
    rw [hpow, show -1 - m = -m - 1 by ring]
    field_simp
    ring
  have hpowerlim :
      Tendsto (fun r : ℝ => r ^ (-m)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hm
  have hloglim :
      Tendsto (fun r : ℝ => Real.log r * r ^ (-m)) atTop (𝓝 0) := by
    have h :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
        (1 : ℝ) m hm).comp Real.tendsto_log_atTop
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    dsimp only [Function.comp_def]
    rw [Real.rpow_one, Real.rpow_def_of_pos hr]
    rw [mul_comm (-m) (Real.log r)]
  have hFlim : Tendsto F atTop (𝓝 0) := by
    simpa only [F, zero_div, zero_add, neg_zero] using
      ((hloglim.div_const m).add
        (hpowerlim.div_const (m ^ 2))).neg
  have hnonneg :
      ∀ r ∈ Ioi (1 : ℝ), 0 ≤ Real.log r * r ^ (-1-m) := by
    intro r hr
    have hr1 : 1 < r := hr
    exact mul_nonneg
      (Real.log_nonneg (le_of_lt hr))
      (Real.rpow_nonneg (by linarith [hr1]) _)
  have hlogint :
      IntegrableOn (fun r : ℝ => Real.log r * r ^ (-1-m)) (Ioi 1) :=
    integrableOn_Ioi_deriv_of_nonneg' hd hnonneg hFlim
  refine ⟨hp, hlogint, ?_, ?_⟩
  · rw [integral_Ioi_rpow_of_lt (by linarith : -1-m < -1) zero_lt_one]
    simp only [Real.one_rpow]
    have hexp : -1 - m + 1 = -m := by ring
    rw [hexp]
    field_simp
  · have hFTC :=
      integral_Ioi_of_hasDerivAt_of_tendsto' hd hlogint hFlim
    simpa only [F, Real.log_one, Real.one_rpow, zero_mul,
      zero_div, zero_add, zero_sub, neg_neg] using hFTC

end RadialShooting.LargeRatioCorrector
