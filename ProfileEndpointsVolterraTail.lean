import ProfileEndpointsTailMass

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialShooting.ProfileEndpoints

/-- A genuine Volterra solution inherits arbitrarily high polynomial
remainders from its source; the total mass and logarithmic moment are
the actual integrals of that source. -/
theorem negative_volterra_power_tail {w f:ℝ→ℝ} {K m:ℝ}
    (hm:1 < m)
    (hfi:IntegrableOn (fun t=>t*f t) (Ioi 0))
    (hji:IntegrableOn (fun t=>t*Real.log t*f t) (Ioi 0))
    (hfn:∀t>0,0 ≤ f t) (hfb:∀t≥1,f t ≤ K*t^(-m-2))
    (hv:∀r>0,w r=w 0-(∫t in 0..r,t*Real.log (r/t)*f t))
    {r:ℝ} (hr:1 ≤ r) :
    |w r+(∫t in Ioi (0:ℝ),t*f t)*Real.log r-
      (w 0+(∫t in Ioi (0:ℝ),t*Real.log t*f t))| ≤
        (K/(m-1))*r^(-m) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hFi : IntervalIntegrable (fun t=>t*f t) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr0.le]
    exact hfi.mono_set (fun t ht=>ht.1)
  have hJi : IntervalIntegrable (fun t=>t*Real.log t*f t) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr0.le]
    exact hji.mono_set (fun t ht=>ht.1)
  have hFt := hfi.mono_set (Ioi_subset_Ioi hr0.le)
  have hJt := hji.mono_set (Ioi_subset_Ioi hr0.le)
  have hFeq := (intervalIntegral.integral_interval_add_Ioi hfi hFt).symm
  have hJeq := (intervalIntegral.integral_interval_add_Ioi hji hJt).symm
  have hkernel : (∫t in 0..r,t*Real.log (r/t)*f t)=
      Real.log r*(∫t in 0..r,t*f t)-(∫t in 0..r,t*Real.log t*f t) := by
    calc
      _=∫t in 0..r,(Real.log r*(t*f t)-t*Real.log t*f t) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hr0.le
        intro t ht
        dsimp only
        rw [Real.log_div hr0.ne' ht.1.ne']
        ring
      _=_ := by rw [intervalIntegral.integral_sub (hFi.const_mul _) hJi,
        intervalIntegral.integral_const_mul]
  let g := fun t=>t*Real.log t*f t-Real.log r*(t*f t)
  have hgi : IntegrableOn g (Ioi r) := hJt.sub (hFt.const_mul _)
  have hgeq : (∫t in Ioi r,g t)=(∫t in Ioi r,t*Real.log t*f t)-
      Real.log r*(∫t in Ioi r,t*f t) := by
    change (∫t in Ioi r,t*Real.log t*f t-Real.log r*(t*f t))=_
    rw [integral_sub hJt (hFt.const_mul _),integral_const_mul]
  have hgn (t:ℝ) (ht:t∈Ioi r) : 0 ≤ g t := by
    have ht0 := hr0.trans ht
    have hl := Real.log_le_log hr0 ht.le
    dsimp only [g]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (mul_nonneg ht0.le (hfn t ht0))]
  have hn : 0 ≤ ∫t in Ioi r,g t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hgn t ht
  have he : w r+(∫t in Ioi (0:ℝ),t*f t)*Real.log r-
      (w 0+(∫t in Ioi (0:ℝ),t*Real.log t*f t))=-(∫t in Ioi r,g t) := by
    rw [hv r hr0,hkernel,hFeq,hJeq,hgeq]
    ring
  have hp := power_tail_integral (by linarith : 0 < m-1) hr0
  rw [show -1-(m-1) = -m by ring,show -(m-1)=1-m by ring] at hp
  have hpoint (t:ℝ) (ht:t∈Ioi r) : g t ≤ (K/r)*t^(-m) := by
    have ht0 := hr0.trans ht
    have hlog : Real.log (t/r) ≤ t/r := by
      linarith [Real.log_le_sub_one_of_pos (div_pos ht0 hr0)]
    have hg : g t=t*Real.log (t/r)*f t := by
      dsimp only [g]
      rw [Real.log_div ht0.ne' hr0.ne']
      ring
    calc
      g t=t*Real.log (t/r)*f t := hg
      _≤t*(t/r)*f t := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog ht0.le) (hfn t ht0)
      _≤t*(t/r)*(K*t^(-m-2)) := mul_le_mul_of_nonneg_left
        (hfb t (hr.trans ht.le)) (by positivity)
      _=(K/r)*t^(-m) := by
        rw [show -m=(-m-2)+(2:ℝ) by ring,Real.rpow_add ht0,Real.rpow_two]
        ring
  rw [he,abs_neg,abs_of_nonneg hn]
  calc
    (∫t in Ioi r,g t) ≤ ∫t in Ioi r,(K/r)*t^(-m) := by
      apply integral_mono_ae hgi (hp.1.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hpoint t ht
    _=(K/r)*(r^(1-m)/(m-1)) := by rw [integral_const_mul,hp.2]
    _=(K/(m-1))*r^(-m) := by
      rw [show 1-m=(1:ℝ)+(-m) by ring,Real.rpow_add hr0,Real.rpow_one]
      field_simp

end RadialShooting.ProfileEndpoints
