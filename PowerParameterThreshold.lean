import PositivePowerLogSmooth
import PowerParameterDefinition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem parameterPower_eq_positivePowerLog {rho : ℝ} (hr : 0<rho) (z : ℝ) :
    parameterPower rho z=PowerParameter.positivePowerLog 0 (1+rho*z,1/rho) := by
  rw [parameterPower,if_pos hr,PowerParameter.positivePowerLog]
  by_cases ha : 0<1+rho*z
  · rw [if_pos ha,max_eq_left ha.le,pow_zero,mul_one]
  · rw [if_neg ha,max_eq_right (le_of_not_gt ha),Real.zero_rpow (one_div_pos.mpr hr).ne']

/-- The literal finite-exponent power is jointly C^n at every positive
parameter with inverse exponent greater than n, including the entire
positive-part threshold. -/
theorem parameterPower_contDiffAt_positive (n : ℕ) {x : ℝ × ℝ}
    (hr : 0<x.1) (hn : (n:ℝ)<1/x.1) :
    ContDiffAt ℝ n (fun y : ℝ × ℝ => parameterPower y.1 y.2) x := by
  have hc : ContDiffAt ℝ n (fun y : ℝ × ℝ => (1+y.1*y.2,1/y.1)) x :=
    (contDiffAt_const.add (contDiffAt_fst.mul contDiffAt_snd)).prodMk
      (contDiffAt_const.div contDiffAt_fst hr.ne')
  have hp := (PowerParameter.positivePowerLog_contDiffAt n 0 hn).comp x hc
  apply hp.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds hr)] with y hy
  exact parameterPower_eq_positivePowerLog hy y.2

theorem parameterPower_iteratedFDeriv_negative (n : ℕ) {x : ℝ × ℝ}
    (hr : 0<x.1) (ha : 1+x.1*x.2<0) :
    iteratedFDeriv ℝ n (fun y : ℝ × ℝ => parameterPower y.1 y.2) x=0 := by
  have hc : Continuous (fun y : ℝ × ℝ => 1+y.1*y.2) :=
    continuous_const.add (continuous_fst.mul continuous_snd)
  have he : (fun y : ℝ × ℝ => parameterPower y.1 y.2) =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds hr),
      hc.continuousAt.eventually (Iio_mem_nhds ha)] with y hy hyA
    exact parameterPower_threshold_zero hy hyA.le
  have hh := (he.iteratedFDeriv ℝ n).self_of_nhds
  simpa only [iteratedFDeriv_fun_zero,Pi.zero_apply] using hh

/-- Every genuine iterated Fréchet derivative through the permitted
order vanishes at the threshold. This follows by continuity from the
open zero region, after joint C^n has actually been proved. -/
theorem parameterPower_iteratedFDeriv_threshold (n : ℕ) {rho z : ℝ}
    (hr : 0<rho) (hn : (n:ℝ)<1/rho) (ha : 1+rho*z=0) :
    iteratedFDeriv ℝ n (fun y : ℝ × ℝ => parameterPower y.1 y.2) (rho,z)=0 := by
  have hc := (parameterPower_contDiffAt_positive n (x := (rho,z)) hr hn).continuousAt_iteratedFDeriv
    (k:=n) le_rfl
  have hmap : Tendsto (fun t : ℝ => (rho,t)) (𝓝[<] z) (𝓝 (rho,z)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.mono_left inf_le_left
  have hlim := hc.tendsto.comp hmap
  have he : (fun t : ℝ => iteratedFDeriv ℝ n
      (fun y : ℝ × ℝ => parameterPower y.1 y.2) (rho,t)) =ᶠ[𝓝[<] z] (fun _ => 0) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply parameterPower_iteratedFDeriv_negative n hr
    change t<z at ht
    nlinarith
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' he.symm)

theorem parameterPower_iteratedFDeriv_continuousAt (N n : ℕ) {x : ℝ × ℝ}
    (hr : 0<x.1) (hN : (N:ℝ)<1/x.1) (hn : n≤N) :
    ContinuousAt (iteratedFDeriv ℝ n (fun y : ℝ × ℝ => parameterPower y.1 y.2)) x :=
  (parameterPower_contDiffAt_positive N hr hN).continuousAt_iteratedFDeriv (by exact_mod_cast hn)

end RadialPower

#print axioms RadialPower.parameterPower_contDiffAt_positive
#print axioms RadialPower.parameterPower_iteratedFDeriv_threshold
