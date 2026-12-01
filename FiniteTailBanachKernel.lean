import FiniteTailPowerKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set Filter MeasureTheory

noncomputable section

namespace RadialShooting

theorem tail_banach_power_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℝ} (hm : 2 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 ≤ D → ∀ f : ℝ → E, ∀ r ≥ 1,
      AEStronglyMeasurable f (volume.restrict (Ioi r)) →
      (∀ t > r, ‖f t‖ ≤ D*t^(-m)) →
      IntegrableOn (fun t => (t*Real.log (t/r)) • f t) (Ioi r) ∧
      IntegrableOn (fun t => t • f t) (Ioi r) ∧
      ‖∫ t in Ioi r, (t*Real.log (t/r)) • f t‖ ≤ C*D*r^(2-m) ∧
      ‖∫ t in Ioi r, t • f t‖ ≤ C*D*r^(2-m) := by
  obtain ⟨L, hL, hlog⟩ := tail_log_power_integral_bound hm
  let C : ℝ := L + 1/(m-2)
  have hm2 : 0 < m-2 := by linarith
  have hC : 0 < C := add_pos hL (one_div_pos.mpr hm2)
  have hLC : L ≤ C := le_add_of_nonneg_right (one_div_nonneg.mpr hm2.le)
  have hMC : 1/(m-2) ≤ C := le_add_of_nonneg_left hL.le
  refine ⟨C, hC, ?_⟩
  intro D hD f r hr hmeas hbound
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have he : 1-m < -1 := by linarith
  have hmajorLog :
      IntegrableOn (fun t => D*(t*Real.log (t/r)*t^(-m))) (Ioi r) :=
    ((hlog r hr0).1).const_mul D
  have hmajorMass :
      IntegrableOn (fun t : ℝ => D*t^(1-m)) (Ioi r) :=
    (integrableOn_Ioi_rpow_of_lt he hr0).const_mul D
  have hcontLog :
      ContinuousOn (fun t : ℝ => t*Real.log (t/r)) (Ioi r) := by
    exact continuousOn_id.mul
      ((continuousOn_id.div_const r).log
        (fun t ht => ne_of_gt (div_pos (hr0.trans ht) hr0)))
  have hmeasLog :
      AEStronglyMeasurable (fun t => (t*Real.log (t/r)) • f t)
        (volume.restrict (Ioi r)) :=
    (hcontLog.aestronglyMeasurable measurableSet_Ioi).smul hmeas
  have hcontMass : ContinuousOn (fun t : ℝ => t) (Ioi r) :=
    continuousOn_id
  have hmeasMass :
      AEStronglyMeasurable (fun t => t • f t)
        (volume.restrict (Ioi r)) :=
    (hcontMass.aestronglyMeasurable measurableSet_Ioi).smul hmeas
  have hboundLog :
      ∀ᵐ t ∂volume.restrict (Ioi r),
        ‖(t*Real.log (t/r)) • f t‖ ≤
          D*(t*Real.log (t/r)*t^(-m)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := hr0.trans ht
    have hlg : 0 ≤ Real.log (t/r) :=
      Real.log_nonneg ((one_le_div hr0).mpr ht.le)
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ht0.le hlg)]
    calc
      _ ≤ (t*Real.log (t/r))*(D*t^(-m)) :=
        mul_le_mul_of_nonneg_left (hbound t ht) (mul_nonneg ht0.le hlg)
      _ = _ := by ring
  have hboundMass :
      ∀ᵐ t ∂volume.restrict (Ioi r),
        ‖t • f t‖ ≤ D*t^(1-m) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := hr0.trans ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    calc
      _ ≤ t*(D*t^(-m)) :=
        mul_le_mul_of_nonneg_left (hbound t ht) ht0.le
      _ = D*t^(1-m) := by
        rw [show 1-m = 1+(-m) by ring, Real.rpow_add ht0,
          Real.rpow_one]
        ring
  have hiLog :
      IntegrableOn (fun t => (t*Real.log (t/r)) • f t) (Ioi r) :=
    hmajorLog.mono' hmeasLog hboundLog
  have hiMass :
      IntegrableOn (fun t => t • f t) (Ioi r) :=
    hmajorMass.mono' hmeasMass hboundMass
  refine ⟨hiLog, hiMass, ?_, ?_⟩
  · calc
      ‖∫ t in Ioi r, (t*Real.log (t/r)) • f t‖
          ≤ ∫ t in Ioi r, D*(t*Real.log (t/r)*t^(-m)) :=
        norm_integral_le_of_norm_le hmajorLog hboundLog
      _ = D*(∫ t in Ioi r, t*Real.log (t/r)*t^(-m)) :=
        integral_const_mul _ _
      _ ≤ D*(L*r^(2-m)) :=
        mul_le_mul_of_nonneg_left (hlog r hr0).2 hD
      _ ≤ C*D*r^(2-m) := by
        have hh := mul_le_mul_of_nonneg_right hLC
          (mul_nonneg hD (Real.rpow_nonneg hr0.le (2-m)))
        simpa only [mul_assoc, mul_comm, mul_left_comm] using hh
  · calc
      ‖∫ t in Ioi r, t • f t‖
          ≤ ∫ t in Ioi r, D*t^(1-m) :=
        norm_integral_le_of_norm_le hmajorMass hboundMass
      _ = D*(-r^(1-m+1)/(1-m+1)) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt he hr0]
      _ = (1/(m-2))*D*r^(2-m) := by
        rw [show 1-m+1 = 2-m by ring]
        simp only [div_eq_mul_inv]
        rw [show (2-m)⁻¹ = -(m-2)⁻¹ by
          rw [show 2-m = -(m-2) by ring, inv_neg]]
        ring
      _ ≤ C*D*r^(2-m) := by
        have hh := mul_le_mul_of_nonneg_right hMC
          (mul_nonneg hD (Real.rpow_nonneg hr0.le (2-m)))
        simpa only [mul_assoc, mul_comm, mul_left_comm] using hh

end RadialShooting

#print axioms RadialShooting.tail_banach_power_bounds
