import RadialGreenMoment
import DiskRadialMass
import DiskShrinkingTail

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace PlanarRadial

lemma radial_log_moment_lower {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hn : ∀ r ∈ Icc 0 1, 0 ≤ f r) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.log (1/ε)*radialMass f ε ≤ ∫ t in 0..1, t*Real.log (1/t)*f t := by
  have hk : ContinuousOn (fun t => t*Real.log (1/t)*f t) (Icc 0 1) := by
    convert! Real.continuous_mul_log.neg.continuousOn.mul hc using 1
    ext t
    simp only [one_div,Real.log_inv,mul_neg,neg_mul,Pi.mul_apply,Pi.neg_apply]
  have hi : IntervalIntegrable (fun t => t*Real.log (1/t)*f t) volume 0 1 :=
    hk.intervalIntegrable_of_Icc (by norm_num : (0:ℝ)≤1)
  have hsub : Icc 0 ε ⊆ Icc (0:ℝ) 1 := fun t ht => ⟨ht.1,ht.2.trans hε1⟩
  calc
    _ = ∫ t in 0..ε, Real.log (1/ε)*(t*f t) := (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ t in 0..ε, t*Real.log (1/t)*f t := by
      apply intervalIntegral.integral_mono_on hε.le
        (continuousOn_const.mul (continuousOn_id.mul (hc.mono hsub)) |>.intervalIntegrable_of_Icc hε.le)
        (hk.mono hsub |>.intervalIntegrable_of_Icc hε.le)
      intro t ht
      change Real.log (1/ε)*(t*f t) ≤ t*Real.log (1/t)*f t
      by_cases ht0 : t = 0
      · simp [ht0]
      · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hl : Real.log (1/ε) ≤ Real.log (1/t) :=
          Real.log_le_log (by positivity) (one_div_le_one_div_of_le htp ht.2)
        have h := mul_le_mul_of_nonneg_left hl (mul_nonneg ht.1 (hn t (hsub ht)))
        nlinarith
    _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl hε.le hε1 (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (mul_nonneg ht.1.le (Real.log_nonneg ((one_le_div ht.1).2 ht.2)))
        (hn t ⟨ht.1.le,ht.2⟩)) hi

end PlanarRadial

namespace PlanarPDE

theorem Solution.disk_center_log_moment_lower_u {p q ε : ℝ} (s : Solution unitDisk p q)
    (hp : 0 < p) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖=1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.log (1/ε) *
      (radialMass (fun t => (rayProfile s.v e t)^p) ε /
        radialMass (fun t => (rayProfile s.v e t)^p) 1) ≤
      s.u 0/radialMass (fun t => (rayProfile s.v e t)^p) 1 := by
  have h := radial_log_moment_lower (s.disk_source_profile_continuous_u hp.le he)
    (fun t ht => Real.rpow_nonneg (s.exchange.disk_profile_nonnegative_u he ht) p) hε hε1
  rw [←s.disk_green_center_u hp.le hru hrv he] at h
  have hm := s.exchange.disk_radial_power_mass_positive_u hp he
  simpa only [mul_div_assoc,Solution.exchange] using div_le_div_of_nonneg_right h hm.le

theorem Solution.disk_shrinking_log_moment_lower_u {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 1 < p) (hq : 0 ≤ q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖=1) (hsmall : diskShrinkingRadius p < 1) :
    (1-diskShrinkingEnvelope p)*Real.log (1/diskShrinkingRadius p) ≤
      s.u 0/radialMass (fun t => (rayProfile s.v e t)^p) 1 := by
  have hp0 := lt_trans zero_lt_one hp
  have hε := diskShrinkingRadius_pos hp
  have hbase := s.disk_center_log_moment_lower_u hp0 hru hrv he hε hsmall.le
  have ht := s.exchange.disk_shrinking_tail_u hq hp hsmall hrv hru
  have hid := s.exchange.disk_radial_mass_defect_u hp0 hrv he hε.le hsmall.le
  rw [←hid] at ht
  have hlog : 0 ≤ Real.log (1/diskShrinkingRadius p) :=
    Real.log_nonneg ((one_le_div hε).2 hsmall.le)
  have hb := mul_le_mul_of_nonneg_right (show 1-diskShrinkingEnvelope p ≤
      radialMass (fun t => (rayProfile s.v e t)^p) (diskShrinkingRadius p) /
        radialMass (fun t => (rayProfile s.v e t)^p) 1 by
      simpa only [Solution.exchange] using (sub_le_comm.1 ht)) hlog
  nlinarith [hb,hbase]

end PlanarPDE

#print axioms PlanarPDE.Solution.disk_center_log_moment_lower_u
#print axioms PlanarPDE.Solution.disk_shrinking_log_moment_lower_u
