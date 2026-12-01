import PositivePowerLogBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace PowerParameter

def positivePowerLogDa (b : ℕ) (x : ℝ × ℝ) : ℝ :=
  x.2*positivePowerLog b (x.1,x.2-1)+(b:ℝ)*positivePowerLog (b-1) (x.1,x.2-1)

theorem positivePowerLogDa_continuousAt (b : ℕ) {x : ℝ × ℝ} (hp : 1<x.2) :
    ContinuousAt (positivePowerLogDa b) x := by
  have hq : 0<x.2-1 := by linarith
  have hc : ContinuousAt (fun y : ℝ × ℝ => (y.1,y.2-1)) x :=
    continuous_fst.continuousAt.prodMk (continuous_snd.continuousAt.sub continuousAt_const)
  exact (continuous_snd.continuousAt.mul ((positivePowerLog_continuousAt b hq).comp hc)).add
    (continuousAt_const.mul ((positivePowerLog_continuousAt (b-1) hq).comp hc))

theorem positivePowerLog_hasDerivAt_a_ne_zero (b : ℕ) {a p : ℝ} (ha : a≠0) :
    HasDerivAt (fun t => positivePowerLog b (t,p)) (positivePowerLogDa b (a,p)) a := by
  rcases ha.lt_or_gt with hn|hp
  · have he : (fun t => positivePowerLog b (t,p)) =ᶠ[𝓝 a] (fun _ => (0:ℝ)) := by
      filter_upwards [Iio_mem_nhds hn] with t ht
      exact positivePowerLog_nonpositive b ht.le
    have hd := (hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq he
    simpa only [positivePowerLogDa,positivePowerLog_nonpositive b hn.le,
      positivePowerLog_nonpositive (b-1) hn.le,mul_zero,add_zero] using hd
  · have hd := (Real.hasDerivAt_rpow_const (p:=p) (Or.inl hp.ne')).mul
      ((Real.hasDerivAt_log hp.ne').pow b)
    have he : (fun t => positivePowerLog b (t,p)) =ᶠ[𝓝 a] (fun t => t^p*(Real.log t)^b) := by
      filter_upwards [Ioi_mem_nhds hp] with t ht
      change 0<t at ht
      simp only [positivePowerLog,if_pos ht]
    have hc : positivePowerLogDa b (a,p)=
        (p*a^(p-1))*(Real.log a)^b+a^p*((b:ℝ)*(Real.log a)^(b-1)*a⁻¹) := by
      simp only [positivePowerLogDa,positivePowerLog,if_pos hp]
      rw [Real.rpow_sub_one hp.ne']
      ring
    rw [hc]
    exact hd.congr_of_eventuallyEq he

/-- The derivative in the positive-part base is an actual derivative
also at the threshold. The value there is obtained by continuous
derivative extension from both half-lines. -/
theorem positivePowerLog_hasDerivAt_a (b : ℕ) {a p : ℝ} (hp : 1<p) :
    HasDerivAt (fun t => positivePowerLog b (t,p)) (positivePowerLogDa b (a,p)) a := by
  by_cases ha : a=0
  · subst a
    apply hasDerivAt_of_hasDerivAt_of_ne (fun t ht => positivePowerLog_hasDerivAt_a_ne_zero b ht)
    · exact (positivePowerLog_continuousAt b (show (0:ℝ)<p by linarith)).comp
        (continuousAt_id.prodMk continuousAt_const)
    · exact (positivePowerLogDa_continuousAt b hp).comp
        (continuousAt_id.prodMk continuousAt_const)
  · exact positivePowerLog_hasDerivAt_a_ne_zero b ha

theorem positivePowerLog_hasDerivAt_p (b : ℕ) (a p : ℝ) :
    HasDerivAt (fun t => positivePowerLog b (a,t)) (positivePowerLog (b+1) (a,p)) p := by
  by_cases ha : 0<a
  · have hd := (Real.hasStrictDerivAt_const_rpow ha p).hasDerivAt.mul_const ((Real.log a)^b)
    simp only [positivePowerLog,if_pos ha]
    convert! hd using 1
    rw [pow_succ]
    ring
  · simpa only [positivePowerLog,if_neg ha] using hasDerivAt_const p (0:ℝ)

def positivePowerLogDerivative (b : ℕ) (x : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ((1:ℝ →L[ℝ] ℝ).smulRight (positivePowerLogDa b x)).coprod
    ((1:ℝ →L[ℝ] ℝ).smulRight (positivePowerLog (b+1) x))

theorem positivePowerLog_hasFDerivAt (b : ℕ) {x : ℝ × ℝ} (hp : 1<x.2) :
    HasFDerivAt (positivePowerLog b) (positivePowerLogDerivative b x) x := by
  have h1 : ∀ᶠ y : ℝ × ℝ in 𝓝 x,
      HasFDerivAt (fun t => positivePowerLog b (t,y.2))
        ((1:ℝ →L[ℝ] ℝ).smulRight (positivePowerLogDa b y)) y.1 := by
    filter_upwards [continuous_snd.continuousAt.eventually (Ioi_mem_nhds hp)] with y hy
    exact (positivePowerLog_hasDerivAt_a b hy).hasFDerivAt
  have h2 : ∀ᶠ y : ℝ × ℝ in 𝓝 x,
      HasFDerivAt (fun t => positivePowerLog b (y.1,t))
        ((1:ℝ →L[ℝ] ℝ).smulRight (positivePowerLog (b+1) y)) y.2 :=
    Filter.Eventually.of_forall (fun y => (positivePowerLog_hasDerivAt_p b y.1 y.2).hasFDerivAt)
  exact (hasStrictFDerivAt_uncurry_coprod
    (f := fun a p => positivePowerLog b (a,p))
    (f₁ := fun a p => (1:ℝ →L[ℝ] ℝ).smulRight (positivePowerLogDa b (a,p)))
    (f₂ := fun a p => (1:ℝ →L[ℝ] ℝ).smulRight (positivePowerLog (b+1) (a,p))) h1 h2
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.continuousAt.comp
      (positivePowerLogDa_continuousAt b hp))
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.continuousAt.comp
      (positivePowerLog_continuousAt (b+1) (by linarith)))).hasFDerivAt

end PowerParameter

#print axioms PowerParameter.positivePowerLog_hasDerivAt_a
#print axioms PowerParameter.positivePowerLog_hasFDerivAt

