import ProfileEndpointsVolterraTail
import LargeRatioCorrectorTailIntegrals

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.ProfileEndpoints

theorem corrected_source_moments_integrable {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ici 0)) {C : ℝ} (_hC : 0 < C)
    (hf : ∀r≥1,|f r+4*r^(-(2:ℝ))| ≤ C*r^(-(4:ℝ))) :
    IntegrableOn (fun r => r*(f r+4*r^(-(2:ℝ)))) (Ioi 1) ∧
    IntegrableOn (fun r => r*Real.log r*(f r+4*r^(-(2:ℝ)))) (Ioi 1) := by
  let g := fun r => f r+4*r^(-(2:ℝ))
  have hpc : ContinuousOn (fun r : ℝ => r^(-(2:ℝ))) (Ioi 1) :=
    continuousOn_id.rpow_const (fun r (hr : r∈Ioi (1:ℝ)) => Or.inl (ne_of_gt (zero_lt_one.trans hr)))
  have hfc : ContinuousOn f (Ioi 1) := by
    apply hc.mono
    intro r hr
    change 0 ≤ r
    exact (zero_lt_one.trans hr).le
  have hgc : ContinuousOn g (Ioi 1) :=
    hfc.add (continuousOn_const.mul hpc)
  have hm := LargeRatioCorrector.power_log_tail_moments (by norm_num : (0:ℝ)<2)
  have hfi : IntegrableOn (fun r : ℝ => C*r^(-(3:ℝ))) (Ioi 1) := by
    change Integrable (fun r : ℝ => C*r^(-(3:ℝ))) (volume.restrict (Ioi 1))
    have hi : Integrable (fun r : ℝ => r^(-1-(2:ℝ))) (volume.restrict (Ioi 1)) := hm.1
    rw [show -1-(2:ℝ) = -3 by norm_num] at hi
    exact hi.const_mul C
  have hji : IntegrableOn (fun r : ℝ => C*(Real.log r*r^(-(3:ℝ)))) (Ioi 1) := by
    change Integrable (fun r : ℝ => C*(Real.log r*r^(-(3:ℝ)))) (volume.restrict (Ioi 1))
    have hi : Integrable (fun r : ℝ => Real.log r*r^(-1-(2:ℝ))) (volume.restrict (Ioi 1)) := hm.2.1
    rw [show -1-(2:ℝ) = -3 by norm_num] at hi
    exact hi.const_mul C
  have hg (r : ℝ) (hr : r∈Ioi (1:ℝ)) : |r*g r| ≤ C*r^(-(3:ℝ)) := by
    have hr0 : 0 < r := zero_lt_one.trans hr
    rw [abs_mul,abs_of_pos hr0]
    calc
      r*|g r| ≤ r*(C*r^(-(4:ℝ))) := mul_le_mul_of_nonneg_left (hf r hr.le) hr0.le
      _ = C*r^(-(3:ℝ)) := by
        rw [show -(3:ℝ)=1+(-4) by norm_num,Real.rpow_add hr0,Real.rpow_one]
        ring
  constructor
  · apply hfi.mono' ((continuousOn_id.mul hgc).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change ‖r*g r‖ ≤ C*r^(-(3:ℝ))
    rw [Real.norm_eq_abs]
    exact hg r hr
  · apply hji.mono' ((Real.continuous_mul_log.continuousOn.mul hgc).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change ‖r*Real.log r*g r‖ ≤ C*(Real.log r*r^(-(3:ℝ)))
    rw [Real.norm_eq_abs,show r*Real.log r*g r=Real.log r*(r*g r) by ring,
      abs_mul,abs_of_nonneg (Real.log_nonneg hr.le)]
    convert! mul_le_mul_of_nonneg_left (hg r hr) (Real.log_nonneg hr.le) using 1
    ring

theorem radial_quadratic_log_identity {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) {r : ℝ} (hr : 1 ≤ r) :
    w r+2*(Real.log r)^2 = w 1+dw 1*Real.log r+
      Real.log r*(∫t in 1..r,t*(f t+4*t^(-(2:ℝ))))-
      (∫t in 1..r,t*Real.log t*(f t+4*t^(-(2:ℝ)))) := by
  let g := fun t => f t+4*t^(-(2:ℝ))
  let F := fun t => t*dw t+4*Real.log t
  let H := fun t => w t+2*(Real.log t)^2-F t*Real.log t
  have hpos (t : ℝ) (ht : t∈Icc 1 r) : 0 < t := zero_lt_one.trans_le ht.1
  have hlog : ContinuousOn Real.log (Icc 1 r) := Real.continuousOn_log.mono (fun t ht => (hpos t ht).ne')
  have hgc : ContinuousOn g (Icc 1 r) :=
    (h.continuous_source.mono (fun t ht => (hpos t ht).le)).add
      (continuousOn_const.mul (continuousOn_id.rpow_const (fun t ht => Or.inl (hpos t ht).ne')))
  have hFc : ContinuousOn F (Icc 1 r) :=
    (continuousOn_id.mul (h.continuous_slope.mono (fun t ht => (hpos t ht).le))).add (continuousOn_const.mul hlog)
  have hHc : ContinuousOn H (Icc 1 r) :=
    ((h.continuous.mono (fun t ht => (hpos t ht).le)).add (continuousOn_const.mul (hlog.pow 2))).sub (hFc.mul hlog)
  have hFd (t : ℝ) (ht : 0 < t) : HasDerivAt F (t*g t) t := by
    have hp : t^(-(2:ℝ))=(t^2)⁻¹ := by rw [Real.rpow_neg ht.le,Real.rpow_two]
    convert! (h.flux_derivative ht).add ((Real.hasDerivAt_log ht.ne').const_mul 4) using 1
    dsimp only [g]
    rw [hp]
    field_simp
  have hHd (t : ℝ) (ht : 0 < t) : HasDerivAt H (-(t*Real.log t*g t)) t := by
    convert! ((h.derivative t ht.le).add (((Real.hasDerivAt_log ht.ne').pow 2).const_mul 2)).sub
      ((hFd t ht).mul (Real.hasDerivAt_log ht.ne')) using 1
    dsimp only [F]
    field_simp
    ring
  have hfi : IntervalIntegrable (fun t => t*g t) volume 1 r :=
    ContinuousOn.intervalIntegrable_of_Icc hr (continuousOn_id.mul hgc)
  have hji : IntervalIntegrable (fun t => t*Real.log t*g t) volume 1 r :=
    ContinuousOn.intervalIntegrable_of_Icc hr (Real.continuous_mul_log.continuousOn.mul hgc)
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hFc
    (fun t ht => hFd t (zero_lt_one.trans ht.1)) hfi
  have hH := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hHc
    (fun t ht => hHd t (zero_lt_one.trans ht.1)) hji.neg
  simp only [F,H,Real.log_one,one_mul,mul_zero,zero_pow (by norm_num : (2:ℕ)≠0),add_zero,sub_zero,
    intervalIntegral.integral_neg] at hF hH
  change w r+2*(Real.log r)^2 = w 1+dw 1*Real.log r+
    Real.log r*(∫t in 1..r,t*g t)-(∫t in 1..r,t*Real.log t*g t)
  have hFl := congrArg (fun t : ℝ => Real.log r*t) hF
  nlinarith [hFl,hH]

/-- Two genuine integrations of the actual radial equation. The same
linear and constant coefficients work for every polynomial error order. -/
theorem radial_quadratic_log_tail {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f)
    (hf : ∀N : ℝ,0<N → ∃C>0,∀r≥1,|f r+4*r^(-(2:ℝ))| ≤ C*r^(-N-2)) :
    ∃γ c : ℝ,∀N : ℝ,0<N → ∃C>0,∀r≥1,
      |w r+2*(Real.log r)^2-γ*Real.log r-c| ≤ C*r^(-N) := by
  let g := fun t => f t+4*t^(-(2:ℝ))
  obtain ⟨K,hK,hb⟩ := hf 2 (by norm_num)
  have hb' : ∀r≥1,|f r+4*r^(-(2:ℝ))| ≤ K*r^(-(4:ℝ)) := by
    simpa only [show -(2:ℝ)-2 = -4 by norm_num] using hb
  obtain ⟨hfi,hji⟩ := corrected_source_moments_integrable h.continuous_source hK hb'
  let M := ∫t in Ioi (1:ℝ),t*g t
  let J := ∫t in Ioi (1:ℝ),t*Real.log t*g t
  refine ⟨dw 1+M,w 1-J,?_⟩
  intro N hN
  let m := N+2
  have hm : 1 < m := by dsimp only [m]; linarith
  obtain ⟨C,hC,hbound⟩ := hf m (by linarith)
  refine ⟨C/(m-1),div_pos hC (by linarith),?_⟩
  intro r hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hFt := hfi.mono_set (Ioi_subset_Ioi hr)
  have hJt := hji.mono_set (Ioi_subset_Ioi hr)
  have hFeq : M=(∫t in 1..r,t*g t)+(∫t in Ioi r,t*g t) :=
    (intervalIntegral.integral_interval_add_Ioi hfi hFt).symm
  have hJeq : J=(∫t in 1..r,t*Real.log t*g t)+(∫t in Ioi r,t*Real.log t*g t) :=
    (intervalIntegral.integral_interval_add_Ioi hji hJt).symm
  let k := fun t => t*Real.log t*g t-Real.log r*(t*g t)
  have hki : IntegrableOn k (Ioi r) := hJt.sub (hFt.const_mul _)
  have hkint : (∫t in Ioi r,k t)=(∫t in Ioi r,t*Real.log t*g t)-Real.log r*(∫t in Ioi r,t*g t) := by
    change (∫t in Ioi r,t*Real.log t*g t-Real.log r*(t*g t))=_
    rw [integral_sub hJt (hFt.const_mul _),integral_const_mul]
  have he : w r+2*(Real.log r)^2-(dw 1+M)*Real.log r-(w 1-J)=∫t in Ioi r,k t := by
    rw [radial_quadratic_log_identity h hr,hFeq,hJeq,hkint]
    ring
  have hp := power_tail_integral (by linarith : 0 < m-1) hr0
  rw [show -1-(m-1) = -m by ring,show -(m-1)=1-m by ring] at hp
  have hpoint (t : ℝ) (ht : t∈Ioi r) : |k t| ≤ (C/r)*t^(-m) := by
    have ht0 := hr0.trans ht
    have hl0 : 0 ≤ Real.log (t/r) := Real.log_nonneg ((one_le_div hr0).mpr ht.le)
    have hlog : Real.log (t/r) ≤ t/r := by linarith [Real.log_le_sub_one_of_pos (div_pos ht0 hr0)]
    have hk : k t=t*Real.log (t/r)*g t := by
      dsimp only [k]
      rw [Real.log_div ht0.ne' hr0.ne']
      ring
    rw [hk,abs_mul,abs_of_nonneg (mul_nonneg ht0.le hl0)]
    calc
      t*Real.log (t/r)*|g t| ≤ t*(t/r)*|g t| := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog ht0.le) (abs_nonneg _)
      _ ≤ t*(t/r)*(C*t^(-m-2)) := mul_le_mul_of_nonneg_left (hbound t (hr.trans ht.le)) (by positivity)
      _ = (C/r)*t^(-m) := by
        rw [show -m=(-m-2)+(2:ℝ) by ring,Real.rpow_add ht0,Real.rpow_two]
        ring
  rw [he]
  calc
    |∫t in Ioi r,k t| ≤ ∫t in Ioi r,|k t| := abs_integral_le_integral_abs
    _ ≤ ∫t in Ioi r,(C/r)*t^(-m) := by
      apply integral_mono_ae hki.abs (hp.1.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hpoint t ht
    _ = (C/(m-1))*r^(-m) := by
      rw [integral_const_mul,hp.2,
        show 1-m=(1:ℝ)+(-m) by ring,Real.rpow_add hr0,Real.rpow_one]
      field_simp
    _ ≤ (C/(m-1))*r^(-N) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr (by dsimp only [m]; linarith)) (by positivity)

end RadialShooting.ProfileEndpoints
