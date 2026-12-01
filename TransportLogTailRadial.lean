import FiniteTailBanachKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.Transport

/-- A local FTC for an actual improper tail, with no assumed tail derivative. -/
theorem integral_tail_hasDerivAt {f : ℝ → ℝ} {a r : ℝ}
    (hc : ContinuousOn f (Ioi a)) (hi : IntegrableOn f (Ioi a)) (hr : a < r) :
    HasDerivAt (fun x => ∫ t in Ioi x, f t) (-f r) r := by
  have hF := intervalIntegral.integral_hasDerivAt_right
    (f:=f) (a:=r) (b:=r) (by simp)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi r hr)
    (hc.continuousAt (Ioi_mem_nhds hr))
  have he : (fun x => ∫ t in Ioi x, f t) =ᶠ[𝓝 r]
      (fun x => (∫ t in Ioi r, f t)-(∫ t in r..x, f t)) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    have hh := intervalIntegral.integral_interval_add_Ioi
      (hi.mono_set (Ioi_subset_Ioi hr.le)) (hi.mono_set (Ioi_subset_Ioi hx.le))
    linarith
  simpa only [zero_sub] using
    (((hasDerivAt_const r (∫ t in Ioi r, f t)).sub hF).congr_of_eventuallyEq he)

def negativeLogTail (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(∫ t in Ioi r, t*Real.log (t/r)*f t)

def massTail (f : ℝ → ℝ) (r : ℝ) : ℝ := ∫ t in Ioi r, t*f t

theorem negativeLogTail_eq {f : ℝ → ℝ} {a r : ℝ} (ha : 0 ≤ a) (hr : a < r)
    (hi : IntegrableOn (fun t => t*f t) (Ioi a))
    (hj : IntegrableOn (fun t => t*Real.log t*f t) (Ioi a)) :
    negativeLogTail f r = -(∫ t in Ioi r, t*Real.log t*f t) + Real.log r*massTail f r := by
  have hr0 : 0 < r := lt_of_le_of_lt ha hr
  have him := hi.mono_set (Ioi_subset_Ioi hr.le)
  have hij := hj.mono_set (Ioi_subset_Ioi hr.le)
  have he : (fun t => t*Real.log (t/r)*f t) =ᵐ[volume.restrict (Ioi r)]
      (fun t => t*Real.log t*f t - Real.log r*(t*f t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.log_div (hr0.trans ht).ne' hr0.ne']
    ring
  unfold negativeLogTail massTail
  rw [integral_congr_ae he,integral_sub hij (him.const_mul _),integral_const_mul]
  ring

theorem negativeLogTail_hasDerivAt {f : ℝ → ℝ} {a r : ℝ}
    (ha : 0 ≤ a) (hc : ContinuousOn f (Ioi a))
    (hi : IntegrableOn (fun t => t*f t) (Ioi a))
    (hj : IntegrableOn (fun t => t*Real.log t*f t) (Ioi a)) (hr : a < r) :
    HasDerivAt (negativeLogTail f) (massTail f r/r) r := by
  have hr0 : 0 < r := lt_of_le_of_lt ha hr
  have hm := integral_tail_hasDerivAt (continuousOn_id.mul hc) hi hr
  have hl := integral_tail_hasDerivAt
    ((continuousOn_id.mul (continuousOn_id.log (fun t ht => (lt_of_le_of_lt ha ht).ne'))).mul hc) hj hr
  have hh := hl.neg.add ((Real.hasDerivAt_log hr0.ne').mul hm)
  have he : negativeLogTail f =ᶠ[𝓝 r]
      (fun x => -(∫ t in Ioi x,t*Real.log t*f t)+Real.log x*massTail f x) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact negativeLogTail_eq ha hx hi hj
  convert! hh.congr_of_eventuallyEq he using 1
  dsimp [massTail]
  ring

theorem massTail_div_hasDerivAt {f : ℝ → ℝ} {a r : ℝ}
    (ha : 0 ≤ a) (hc : ContinuousOn f (Ioi a))
    (hi : IntegrableOn (fun t => t*f t) (Ioi a)) (hr : a < r) :
    HasDerivAt (fun x => massTail f x/x) (-f r-massTail f r/r^2) r := by
  have hr0 : 0 < r := lt_of_le_of_lt ha hr
  have hh := (integral_tail_hasDerivAt (continuousOn_id.mul hc) hi hr).div
    (hasDerivAt_id r) hr0.ne'
  convert! hh using 1
  dsimp [massTail]
  field_simp

theorem negativeLogTail_second_hasDerivAt {f : ℝ → ℝ} {a r : ℝ}
    (ha : 0 ≤ a) (hc : ContinuousOn f (Ioi a))
    (hi : IntegrableOn (fun t => t*f t) (Ioi a))
    (hj : IntegrableOn (fun t => t*Real.log t*f t) (Ioi a)) (hr : a < r) :
    HasDerivAt (deriv (negativeLogTail f)) (-f r-massTail f r/r^2) r := by
  apply (massTail_div_hasDerivAt ha hc hi hr).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact (negativeLogTail_hasDerivAt ha hc hi hj hx).deriv

/-- Continuity of the source suffices for two true radial derivatives of
the logarithmic tail; no mixed derivative is introduced as an assumption. -/
theorem negativeLogTail_contDiffOn_two {f : ℝ → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hc : ContinuousOn f (Ioi a))
    (hi : IntegrableOn (fun t => t*f t) (Ioi a))
    (hj : IntegrableOn (fun t => t*Real.log t*f t) (Ioi a)) :
    ContDiffOn ℝ 2 (negativeLogTail f) (Ioi a) := by
  have hm : ContinuousOn (massTail f) (Ioi a) := by
    intro r hr
    exact (integral_tail_hasDerivAt (continuousOn_id.mul hc) hi hr).continuousAt.continuousWithinAt
  have hdcont : ContinuousOn (fun r => -f r-massTail f r/r^2) (Ioi a) :=
    hc.neg.sub (hm.div (continuousOn_id.pow 2) (fun r hr => pow_ne_zero 2 (lt_of_le_of_lt ha hr).ne'))
  have hQ : ContDiffOn ℝ 1 (fun r => massTail f r/r) (Ioi a) := by
    rw [show (1:ℕ∞ω)=0+1 from rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun r hr => (massTail_div_hasDerivAt ha hc hi hr).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    rw [contDiffOn_zero]
    exact hdcont.congr (fun r hr => (massTail_div_hasDerivAt ha hc hi hr).deriv)
  rw [show (2:ℕ∞ω)=1+1 from rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun r hr => (negativeLogTail_hasDerivAt ha hc hi hj hr).differentiableAt.differentiableWithinAt,
    by simp,?_⟩
  exact hQ.congr (fun r hr => (negativeLogTail_hasDerivAt ha hc hi hj hr).deriv)

end RadialPower.Transport
