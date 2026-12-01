import RadialShootingBasic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace RadialShooting

noncomputable def entireHamiltonian {s : ℝ} (sol : Solution s) (r : ℝ) : ℝ :=
  (r*sol.du r+2)*(r*sol.dv r+2)+r^2*(Real.exp (sol.u r)+Real.exp (sol.v r))

lemma Solution.hamiltonian_derivative {s : ℝ} (sol : Solution s) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (entireHamiltonian sol) 0 r := by
  have hu := sol.equation_u.flux_derivative hr
  have hv := sol.equation_v.flux_derivative hr
  have heU := (sol.equation_u.derivative r hr.le).exp
  have heV := (sol.equation_v.derivative r hr.le).exp
  have hh := ((hu.add_const 2).mul (hv.add_const 2)).add
    (((hasDerivAt_id r).pow 2).mul (heU.add heV))
  convert! hh using 1
  simp only [Pi.add_apply,Pi.pow_apply,id_eq,pow_one,Nat.reduceSub,mul_one]
  ring

theorem Solution.hamiltonian_identity {s : ℝ} (sol : Solution s) {r : ℝ} (hr : 0 ≤ r) :
    entireHamiltonian sol r=4 := by
  have hc : ContinuousOn (entireHamiltonian sol) (Icc 0 r) := by
    apply ContinuousOn.mono _ (fun t (ht : t ∈ Icc 0 r) => ht.1)
    exact ((continuousOn_id.mul sol.equation_u.continuous_slope).add continuousOn_const).mul
      ((continuousOn_id.mul sol.equation_v.continuous_slope).add continuousOn_const) |>.add
      ((continuousOn_id.pow 2).mul ((Real.continuous_exp.comp_continuousOn sol.equation_u.continuous).add
        (Real.continuous_exp.comp_continuousOn sol.equation_v.continuous)))
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hc
    (fun t (ht : t ∈ Ioo 0 r) => sol.hamiltonian_derivative ht.1) (intervalIntegrable_const (c := (0:ℝ)))
  have h0 : entireHamiltonian sol 0=4 := by simp [entireHamiltonian]; norm_num
  simp only [intervalIntegral.integral_zero,h0] at hh
  linarith

/-- A nonnegative decreasing radial density of finite planar mass satisfies
r² f(r)→0, proved by its mass on [r/2,r]. -/
theorem radial_density_decay {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ici 0)) (hpos : ∀ t ≥ 0, 0 ≤ f t)
    (hmono : AntitoneOn f (Ici 0))
    (hi : IntegrableOn (fun t => t*f t) (Ioi 0)) :
    Tendsto (fun r => r^2*f r) atTop (𝓝 0) := by
  have hbound (r : ℝ) (hr : 0 < r) :
      r^2*f r ≤ (8/3:ℝ)*(∫ t in Ioi (r/2),t*f t) := by
    have ha : 0 ≤ r/2 := by positivity
    have hab : r/2 ≤ r := by linarith
    have hi1 : IntervalIntegrable (fun t => t*f r) volume (r/2) r :=
      (continuous_id.mul continuous_const).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => t*f t) volume (r/2) r :=
      ((continuousOn_id.mul hc).mono (fun t (ht : t ∈ Icc (r/2) r) => ha.trans ht.1)).intervalIntegrable_of_Icc hab
    have hcomp := intervalIntegral.integral_mono_on hab hi1 hi2 (fun t ht =>
      mul_le_mul_of_nonneg_left (hmono (ha.trans ht.1) hr.le ht.2) (ha.trans ht.1))
    have hid : (∫ t in (r/2)..r,t*f r) = (3/8:ℝ)*r^2*f r := by
      rw [intervalIntegral.integral_mul_const]
      simp only [integral_id]
      ring
    rw [hid] at hcomp
    have htail : (∫ t in (r/2)..r,t*f t) ≤ ∫ t in Ioi (r/2),t*f t := by
      rw [intervalIntegral.integral_of_le hab]
      exact setIntegral_mono_set (hi.mono_set (Ioi_subset_Ioi ha)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (ha.trans (le_of_lt ht)) (hpos t (ha.trans (le_of_lt ht))))
        (Filter.Eventually.of_forall (fun t ht => ht.1))
    linarith
  have hlim : Tendsto (fun r : ℝ => (8/3:ℝ)*(∫ t in Ioi (r/2),t*f t)) atTop (𝓝 0) := by
    simpa only [mul_zero,id_eq] using (tendsto_integral_Ioi_zero
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2)) (f := fun t => t*f t)).const_mul (8/3:ℝ)
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    exact mul_nonneg (sq_nonneg _) (hpos r hr)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact hbound r hr

lemma positive_radial_mass {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (hp : ∀ r ≥ 0, 0 < f r) (hi : IntegrableOn (fun r => r*f r) (Ioi 0)) :
    0 < ∫ r in Ioi 0,r*f r := by
  have hi1 : IntervalIntegrable (fun r => r*f r) volume 0 1 :=
    ((continuousOn_id.mul hc).mono (fun r (hr : r ∈ Icc 0 1) => hr.1)).intervalIntegrable_of_Icc (by norm_num)
  have hpos : 0 < ∫ r in (0:ℝ)..1,r*f r :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hi1 (fun r hr => mul_pos hr.1 (hp r hr.1.le)) (by norm_num)
  apply hpos.trans_le
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact setIntegral_mono_set hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (le_of_lt hr) (hp r (le_of_lt hr)).le)
    (Filter.Eventually.of_forall (fun r hr => hr.1))

/-- The entire-profile mass identity and the strict threshold 2 follow from
the actual ODE and integrability of the two true sources. -/
theorem Solution.finite_mass_identity {s : ℝ} (sol : Solution s)
    (hiU : IntegrableOn (fun r => r*Real.exp (sol.u r)) (Ioi 0))
    (hiV : IntegrableOn (fun r => r*Real.exp (sol.v r)) (Ioi 0)) :
    let a := ∫ r in Ioi 0,r*Real.exp (sol.v r)
    let b := ∫ r in Ioi 0,r*Real.exp (sol.u r)
    2<a ∧ 2<b ∧ a*b=2*(a+b) := by
  let a := ∫ r in Ioi 0,r*Real.exp (sol.v r)
  let b := ∫ r in Ioi 0,r*Real.exp (sol.u r)
  have hucont : ContinuousOn (fun r => Real.exp (sol.u r)) (Ici 0) :=
    Real.continuous_exp.comp_continuousOn sol.equation_u.continuous
  have hvcont : ContinuousOn (fun r => Real.exp (sol.v r)) (Ici 0) :=
    Real.continuous_exp.comp_continuousOn sol.equation_v.continuous
  have hdec := sol.decrease_and_tendsto
  have huDecay : Tendsto (fun r => r^2*Real.exp (sol.u r)) atTop (𝓝 0) :=
    radial_density_decay hucont (fun r _ => (Real.exp_pos _).le)
      (fun x hx y hy hxy => Real.exp_le_exp.mpr (hdec.1.antitoneOn hx hy hxy)) hiU
  have hvDecay : Tendsto (fun r => r^2*Real.exp (sol.v r)) atTop (𝓝 0) :=
    radial_density_decay hvcont (fun r _ => (Real.exp_pos _).le)
      (fun x hx y hy hxy => Real.exp_le_exp.mpr (hdec.2.1.antitoneOn hx hy hxy)) hiV
  have hdu : Tendsto (fun r => r*sol.du r) atTop (𝓝 (-a)) := by
    apply ((intervalIntegral_tendsto_integral_Ioi 0 hiV tendsto_id).neg).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    have hh := sol.negative_equation_u.flux hr
    dsimp only [radialMass] at hh
    simp only [id_eq]
    linarith
  have hdv : Tendsto (fun r => r*sol.dv r) atTop (𝓝 (-b)) := by
    apply ((intervalIntegral_tendsto_integral_Ioi 0 hiU tendsto_id).neg).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    have hh := sol.negative_equation_v.flux hr
    dsimp only [radialMass] at hh
    simp only [id_eq]
    linarith
  have hHlim : Tendsto (entireHamiltonian sol) atTop (𝓝 ((-a+2)*(-b+2))) := by
    have hh := ((hdu.add_const 2).mul (hdv.add_const 2)).add (huDecay.add hvDecay)
    change Tendsto (fun r => (r*sol.du r+2)*(r*sol.dv r+2)+
      r^2*(Real.exp (sol.u r)+Real.exp (sol.v r))) atTop (𝓝 ((-a+2)*(-b+2)))
    simpa only [mul_add,add_zero] using hh
  have hHconst : Tendsto (entireHamiltonian sol) atTop (𝓝 4) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    exact (sol.hamiltonian_identity hr).symm
  have hid := tendsto_nhds_unique hHlim hHconst
  have ha : 0 < a := positive_radial_mass hvcont (fun r _ => Real.exp_pos _) hiV
  have hb : 0 < b := positive_radial_mass hucont (fun r _ => Real.exp_pos _) hiU
  have hab : a*b=2*(a+b) := by nlinarith only [hid]
  change 2<a ∧ 2<b ∧ a*b=2*(a+b)
  refine ⟨?_,?_,hab⟩
  · nlinarith only [hab,ha,hb]
  · nlinarith only [hab,ha,hb]

end RadialShooting

#print axioms RadialShooting.Solution.hamiltonian_derivative
#print axioms RadialShooting.Solution.hamiltonian_identity
#print axioms RadialShooting.radial_density_decay
#print axioms RadialShooting.positive_radial_mass
#print axioms RadialShooting.Solution.finite_mass_identity
