import RadialFlux
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace PlanarRadial

lemma radialMass_hasDerivAt {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {r : ℝ} (hr : r ∈ Ioo 0 1) : HasDerivAt (radialMass f) (r * f r) r := by
  have hc : ContinuousOn (fun t => t * f t) (Icc 0 1) := continuousOn_id.mul hf
  have hi : IntervalIntegrable (fun t => t * f t) volume 0 r :=
    (hc.mono (fun t ht => ⟨ht.1, ht.2.trans hr.2.le⟩)).intervalIntegrable_of_Icc hr.1.le
  exact intervalIntegral.integral_hasDerivAt_right hi
    ⟨Icc 0 1, Icc_mem_nhds hr.1 hr.2, hc.aestronglyMeasurable measurableSet_Icc⟩
    (hc.continuousAt (Icc_mem_nhds hr.1 hr.2))

/-- The apparent logarithmic singularity at the center is removed by the
actual flux identity and continuity of the first derivative through zero. -/
lemma radial_mass_mul_log_continuousOn {w f : ℝ → ℝ}
    (hdc : ContinuousOn (deriv w) (Ico 0 1))
    (hf : ContinuousOn f (Icc 0 1))
    (hflux : ∀ r ∈ Ico 0 1, r * deriv w r = -radialMass f r) :
    ContinuousOn (fun r => radialMass f r * Real.log r) (Icc 0 1) := by
  have hc0 : ContinuousOn (fun r => radialMass f r * Real.log r) (Ico 0 1) := by
    have h := hdc.neg.mul Real.continuous_mul_log.continuousOn
    apply h.congr
    intro r hr
    have he := hflux r hr
    dsimp
    nlinarith [congrArg (fun z : ℝ => z * Real.log r) he]
  intro r hr
  by_cases hz : r = 0
  · subst r
    apply (hc0 0 ⟨le_rfl, by norm_num⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht ht1
    exact ⟨ht.1, ht1⟩
  · exact ((radialMass_continuousOn hf) r hr).mul
      (Real.continuousAt_log hz).continuousWithinAt

/-- Exact logarithmic Green formula at the center, obtained from the radial
ODE/flux and ordinary FTC including both endpoints. -/
theorem radial_green_center_of_flux {w f : ℝ → ℝ}
    (hc : ContinuousOn w (Icc 0 1))
    (hd : ∀ r ∈ Ioo 0 1, HasDerivAt w (deriv w r) r)
    (hdc : ContinuousOn (deriv w) (Ico 0 1))
    (hf : ContinuousOn f (Icc 0 1))
    (hflux : ∀ r ∈ Ico 0 1, r * deriv w r = -radialMass f r)
    (hb : w 1 = 0) :
    w 0 = ∫ t in 0..1, t * Real.log (1 / t) * f t := by
  let H : ℝ → ℝ := fun r => w r + radialMass f r * Real.log r
  have hHc : ContinuousOn H (Icc 0 1) := hc.add (radial_mass_mul_log_continuousOn hdc hf hflux)
  have hHd : ∀ r ∈ Ioo 0 1, HasDerivAt H (r * Real.log r * f r) r := by
    intro r hr
    have h := (hd r hr).add ((radialMass_hasDerivAt hf hr).mul (Real.hasDerivAt_log hr.1.ne'))
    have he := radial_deriv_eq_of_flux hflux hr
    convert! h using 1
    rw [he]
    field_simp [hr.1.ne']
    ring
  have hcont : ContinuousOn (fun r => r * Real.log r * f r) (Icc 0 1) :=
    Real.continuous_mul_log.continuousOn.mul hf
  have hint : IntervalIntegrable (fun r => r * Real.log r * f r) volume 0 1 :=
    hcont.intervalIntegrable_of_Icc (by norm_num)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ)≤1)
    hHc hHd hint
  simp only [H, Real.log_one, mul_zero, add_zero, hb, zero_sub, Real.log_zero] at h
  have hneg : (∫ t in 0..1, t * Real.log (1 / t) * f t) =
      -(∫ t in 0..1, t * Real.log t * f t) := by
    simp only [one_div, Real.log_inv, mul_neg, neg_mul, intervalIntegral.integral_neg]
  rw [hneg, h]
  exact (neg_neg _).symm

/-- The center formula derived from the actual planar Laplacian and radiality. -/
theorem disk_radial_green_center
    {w : Plane → ℝ} {f : ℝ → ℝ} {e : Plane} (he : ‖e‖ = 1)
    (hc : ContinuousOn w (Metric.closedBall (0 : Plane) 1))
    (hC2 : ∀ x ∈ Metric.ball (0 : Plane) 1, ContDiffAt ℝ 2 w x)
    (hrad : RadialOnDisk w) (hf : ContinuousOn f (Icc 0 1))
    (hb : ∀ x ∈ Metric.sphere (0 : Plane) 1, w x = 0)
    (hPDE : ∀ x ∈ Metric.ball (0 : Plane) 1,
      -Laplacian.laplacian w x = f ‖x‖) :
    w 0 = ∫ t in 0..1, t * Real.log (1 / t) * f t := by
  have hc2 (r) (hr : r ∈ Ico 0 1) := rayProfile_contDiffAt he hC2 hr
  have h := radial_green_center_of_flux (w := rayProfile w e) (rayProfile_continuousOn he hc)
    (fun r hr => ((hc2 r ⟨hr.1.le, hr.2⟩).differentiableAt (by norm_num)).hasDerivAt)
    (fun r hr => ((hc2 r hr).derivWithin
      (by norm_num : (0:ℕ∞ω)+1 ≤ 2)).continuousAt.continuousWithinAt) hf
    (fun r hr => disk_radial_flux he hC2 hrad hf hPDE hr) (rayProfile_boundary he hb)
  simpa only [rayProfile, zero_smul] using h

end PlanarRadial

namespace PlanarPDE
open PlanarRadial

theorem Solution.disk_green_center_u {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 0 ≤ p) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) :
    s.u 0 = ∫ t in 0..1, t * Real.log (1 / t) * (rayProfile s.v e t)^p := by
  apply disk_radial_green_center he (by simpa only [unitDisk_closure] using s.continuous_u)
    s.smooth_u hru (s.disk_source_profile_continuous_u hp he)
    (by simpa only [unitDisk_frontier] using s.boundary_u)
  intro x hx
  rw [s.equation_u x hx, radial_eq_rayProfile hrv he hx]

theorem Solution.disk_green_center_v {p q : ℝ} (s : Solution unitDisk p q)
    (hq : 0 ≤ q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) :
    s.v 0 = ∫ t in 0..1, t * Real.log (1 / t) * (rayProfile s.u e t)^q :=
  s.exchange.disk_green_center_u hq hrv hru he

end PlanarPDE

#print axioms PlanarRadial.radialMass_hasDerivAt
#print axioms PlanarRadial.radial_mass_mul_log_continuousOn
#print axioms PlanarRadial.disk_radial_green_center
#print axioms PlanarPDE.Solution.disk_green_center_u
#print axioms PlanarPDE.Solution.disk_green_center_v



