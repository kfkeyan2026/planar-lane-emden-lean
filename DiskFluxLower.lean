import LaplaceMoments
import DiskGreenUpper
import DiskTorsion

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory Real PlanarRadial
open scoped Topology
noncomputable section

namespace PlanarPDE

/-- The actual central Green value is bounded by the elementary Laplace maximum. -/
theorem Solution.disk_laplace_peak_upper {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 0 < p) (hq : 0 < q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    s.u 0 ≤ (radialMass (fun r => (rayProfile s.u e r)^q) 1 *
      (p/(exp 1*α)))^p / (2-α)^2 := by
  rw [s.disk_green_center_u hp.le hru hrv he, radial_log_integral_to_laplace]
  apply laplace_source_bound (s.disk_radial_power_mass_positive_u hq he) hp hα hα2
  intro t ht
  change 0 < t at ht
  have hr : exp (-t) ∈ Ioo (0:ℝ) 1 :=
    ⟨exp_pos _, by rw [exp_lt_one_iff]; linarith⟩
  refine ⟨(rayProfile_positive he s.positive_v hr).le, ?_⟩
  have hu := s.disk_green_log_upper_v hq hru hrv he ⟨hr.1, hr.2.le⟩
  simpa only [one_div, log_inv, log_exp, neg_neg] using hu

lemma Solution.disk_center_gt_one {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 1 < p) (hq : 1 < q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v) :
    1 < s.u 0 ∧ 1 < s.v 0 := by
  have hpq : 0 < p*q-1 := by nlinarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hq)]
  have h := s.disk_elementary_peak_lower hp hq hru hrv
  exact ⟨(one_lt_rpow (by norm_num) (div_pos (by linarith) hpq)).trans_le h.1,
    (one_lt_rpow (by norm_num) (div_pos (by linarith) hpq)).trans_le h.2⟩

end PlanarPDE

namespace PlanarRadial

lemma flux_lower_of_laplace_bound {M b p α : ℝ}
    (hM : 1 ≤ M) (hb : 0 < b) (hp : 0 < p) (hα : 0 < α) (hα2 : α < 2)
    (hbound : M ≤ (b*(p/(exp 1*α)))^p/(2-α)^2) :
    exp 1*α * exp (2*log (2-α)/p) ≤ p*b := by
  have hη : 0 < 2-α := by linarith
  have hX : 0 < b*(p/(exp 1*α)) := by positivity
  have hpwr : (2-α)^2 ≤ (b*(p/(exp 1*α)))^p := by
    have := (le_div_iff₀ (sq_pos_of_pos hη)).mp (hM.trans hbound)
    simpa only [one_mul] using this
  have hlog := log_le_log (sq_pos_of_pos hη) hpwr
  rw [log_pow, log_rpow hX] at hlog
  have hquot : 2*log (2-α)/p ≤ log (b*(p/(exp 1*α))) :=
    (div_le_iff₀ hp).mpr (by nlinarith [hlog])
  have hexp := exp_le_exp.mpr hquot
  rw [exp_log hX] at hexp
  have := mul_le_mul_of_nonneg_left hexp (mul_pos (exp_pos 1) hα).le
  convert! this using 1
  field_simp

end PlanarRadial

namespace PlanarPDE

/-- A finite-exponent lower bound on the actual outward flux of the second component. -/
theorem Solution.disk_flux_lower_fixed {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 1 < p) (hq : 1 < q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    exp 1*α * exp (2*log (2-α)/p) ≤
      p * radialMass (fun r => (rayProfile s.u e r)^q) 1 := by
  exact flux_lower_of_laplace_bound (s.disk_center_gt_one hp hq hru hrv).1.le
    (s.disk_radial_power_mass_positive_u (by linarith) he) (by linarith) hα hα2
    (s.disk_laplace_peak_upper (by linarith) (by linarith) hru hrv he hα hα2)

/-- A uniform finite-exponent lower bound, useful without taking a limit. -/
theorem Solution.disk_flux_lower_e {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 1 < p) (hq : 1 < q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) :
    exp 1 ≤ p * radialMass (fun r => (rayProfile s.u e r)^q) 1 := by
  simpa only [show (2:ℝ)-1=1 by norm_num, log_one, mul_zero, zero_div, exp_zero, mul_one]
    using s.disk_flux_lower_fixed hp hq hru hrv he
    (show (0:ℝ)<1 by norm_num) (show (1:ℝ)<2 by norm_num)

/-- The sharp lower asymptotic flux bound, expressed without a boundedness premise. -/
theorem disk_flux_lower_eventually_b {p q : ℕ → ℝ} (s : ∀ n, Solution unitDisk (p n) (q n))
    (hp : ∀ n, 1 < p n) (hq : ∀ n, 1 < q n)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v)
    (hptop : Tendsto p atTop atTop) {e : Plane} (he : ‖e‖ = 1)
    {c : ℝ} (hc : c < 2*exp 1) :
    ∀ᶠ n in atTop, c ≤ p n * radialMass (fun r => (rayProfile (s n).u e r)^(q n)) 1 := by
  have hcdiv : c/exp 1 < 2 := (div_lt_iff₀ (exp_pos 1)).mpr (by nlinarith [hc])
  have hmax : max 0 (c/exp 1) < 2 := max_lt (by norm_num) hcdiv
  obtain ⟨α, hlow, hα2⟩ := exists_between hmax
  have hα : 0 < α := (le_max_left _ _).trans_lt hlow
  have hcα : c < exp 1*α := by
    have h := (div_lt_iff₀ (exp_pos 1)).mp ((le_max_right _ _).trans_lt hlow)
    nlinarith [h]
  have ht : Tendsto (fun n => exp 1*α * exp (2*log (2-α)/p n)) atTop (𝓝 (exp 1*α)) := by
    have ht' := ((Real.continuous_exp.tendsto 0).comp
      (hptop.const_div_atTop (2*log (2-α)))).const_mul (exp 1*α)
    simp only [exp_zero, mul_one] at ht'
    convert! ht' using 1
  filter_upwards [ht.eventually_const_lt hcα] with n hn
  exact hn.le.trans ((s n).disk_flux_lower_fixed (hp n) (hq n) (hru n) (hrv n) he hα hα2)

/-- The exchanged sharp lower asymptotic flux bound. -/
theorem disk_flux_lower_eventually_a {p q : ℕ → ℝ} (s : ∀ n, Solution unitDisk (p n) (q n))
    (hp : ∀ n, 1 < p n) (hq : ∀ n, 1 < q n)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v)
    (hqtop : Tendsto q atTop atTop) {e : Plane} (he : ‖e‖ = 1)
    {c : ℝ} (hc : c < 2*exp 1) :
    ∀ᶠ n in atTop, c ≤ q n * radialMass (fun r => (rayProfile (s n).v e r)^(p n)) 1 :=
  disk_flux_lower_eventually_b (fun n => (s n).exchange) hq hp hrv hru hqtop he hc

end PlanarPDE

#print axioms PlanarPDE.Solution.disk_laplace_peak_upper
#print axioms PlanarPDE.Solution.disk_flux_lower_fixed
#print axioms PlanarPDE.Solution.disk_flux_lower_e
#print axioms PlanarPDE.disk_flux_lower_eventually_b
#print axioms PlanarPDE.disk_flux_lower_eventually_a
