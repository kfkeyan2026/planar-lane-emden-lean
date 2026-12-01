import RadialPohozaev
import DiskPolarIntegral
import Mathlib.Analysis.Calculus.Gradient.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
noncomputable section

namespace PlanarRadial

/-- Actual Euclidean gradient of a radial C² function away from the center. -/
theorem disk_radial_gradient
    {w : Plane → ℝ} {e x : Plane} (he : ‖e‖ = 1)
    (hC2 : ∀ y ∈ Metric.ball (0 : Plane) 1, ContDiffAt ℝ 2 w y)
    (hrad : RadialOnDisk w) (hx : x ∈ Metric.ball (0 : Plane) 1) (hx0 : x ≠ 0) :
    gradient w x = (deriv (rayProfile w e) ‖x‖ / ‖x‖) • x := by
  have heq : w =ᶠ[𝓝 x] (fun y => rayProfile w e ‖y‖) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact radial_eq_rayProfile hrad he hy
  have hr : ‖x‖ ∈ Ico 0 1 := ⟨norm_nonneg x, by simpa only [Metric.mem_ball, dist_zero_right] using hx⟩
  have hW := (rayProfile_contDiffAt he hC2 hr).differentiableAt (by norm_num)
  have hn := (contDiffAt_norm ℝ hx0 : ContDiffAt ℝ 2 (fun y : Plane => ‖y‖) x).differentiableAt (by norm_num)
  apply ext_inner_right ℝ
  intro y
  rw [inner_gradient_left, heq.fderiv_eq, fderiv_fun_comp x hW hn]
  simp only [ContinuousLinearMap.comp_apply, fderiv_eq_deriv_mul,
    RadialLaplacian.fderiv_norm_apply hx0, real_inner_smul_left]
  ring

lemma disk_radial_gradient_inner
    {u v : Plane → ℝ} {e x : Plane} (he : ‖e‖ = 1)
    (hC2u : ∀ y ∈ Metric.ball (0 : Plane) 1, ContDiffAt ℝ 2 u y)
    (hC2v : ∀ y ∈ Metric.ball (0 : Plane) 1, ContDiffAt ℝ 2 v y)
    (hru : RadialOnDisk u) (hrv : RadialOnDisk v)
    (hx : x ∈ Metric.ball (0 : Plane) 1) (hx0 : x ≠ 0) :
    ⟪gradient u x, gradient v x⟫_ℝ =
      deriv (rayProfile u e) ‖x‖ * deriv (rayProfile v e) ‖x‖ := by
  rw [disk_radial_gradient he hC2u hru hx hx0, disk_radial_gradient he hC2v hrv hx hx0,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr hx0]

/-- The radial gradient-energy integrand, represented by continuous source fluxes. -/
def radialGradientIntegrand (u v : ℝ → ℝ) (p q r : ℝ) : ℝ :=
  radialMass (fun t => (v t)^p) r * radialMass (fun t => (u t)^q) r / r

lemma radialGradientIntegrand_eq {u v : ℝ → ℝ} {p q r : ℝ}
    (hfu : r * deriv u r = -radialMass (fun t => (v t)^p) r)
    (hfv : r * deriv v r = -radialMass (fun t => (u t)^q) r) :
    radialGradientIntegrand u v p q r = r * deriv u r * deriv v r := by
  have heu : radialMass (fun t => (v t)^p) r = -(r * deriv u r) := by linarith
  have hev : radialMass (fun t => (u t)^q) r = -(r * deriv v r) := by linarith
  simp only [radialGradientIntegrand, heu, hev, neg_mul_neg]
  by_cases hr : r = 0
  · simp [hr]
  · field_simp

lemma radialGradientIntegrand_continuousOn {u v : ℝ → ℝ} {p q : ℝ}
    (hcu : ContinuousOn u (Icc 0 1)) (hcv : ContinuousOn v (Icc 0 1))
    (hdcu : ContinuousOn (deriv u) (Ico 0 1)) (hdcv : ContinuousOn (deriv v) (Ico 0 1))
    (hp : 0 < p) (hq : 0 < q)
    (hfu : ∀ r ∈ Ico 0 1, r * deriv u r = -radialMass (fun t => (v t)^p) r)
    (hfv : ∀ r ∈ Ico 0 1, r * deriv v r = -radialMass (fun t => (u t)^q) r) :
    ContinuousOn (radialGradientIntegrand u v p q) (Icc 0 1) := by
  have hA := radialMass_continuousOn (radial_source_continuousOn hcv hp.le)
  have hB := radialMass_continuousOn (radial_source_continuousOn hcu hq.le)
  have hc0 : ContinuousOn (radialGradientIntegrand u v p q) (Ico 0 1) := by
    apply ((continuousOn_id.mul hdcu).mul hdcv).congr
    intro r hr
    exact radialGradientIntegrand_eq (hfu r hr) (hfv r hr)
  intro r hr
  by_cases hz : r = 0
  · subst r
    apply (hc0 0 ⟨le_rfl, by norm_num⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht ht1
    exact ⟨ht.1, ht1⟩
  · exact ((hA r hr).mul (hB r hr)).div continuousWithinAt_id hz

/-- Actual integration by parts in the radial variable: gradient energy equals
source energy. Endpoint vanishing is proved from the source masses and boundary data. -/
theorem radial_gradient_energy_eq {u v : ℝ → ℝ} {p q : ℝ}
    (hcu : ContinuousOn u (Icc 0 1)) (hcv : ContinuousOn v (Icc 0 1))
    (hdcu : ContinuousOn (deriv u) (Ico 0 1)) (hdcv : ContinuousOn (deriv v) (Ico 0 1))
    (hp : 0 < p) (hq : 0 < q)
    (hu : ∀ r ∈ Ioo 0 1, 0 < u r)
    (hdu : ∀ r ∈ Ioo 0 1, HasDerivAt u (deriv u r) r)
    (hfu : ∀ r ∈ Ico 0 1, r * deriv u r = -radialMass (fun t => (v t)^p) r)
    (hfv : ∀ r ∈ Ico 0 1, r * deriv v r = -radialMass (fun t => (u t)^q) r)
    (hbu : u 1 = 0) :
    (∫ r in 0..1, radialGradientIntegrand u v p q r) = radialEnergy u q := by
  have hB := radialMass_continuousOn (radial_source_continuousOn hcu hq.le)
  have hduB : ∀ r ∈ Ioo 0 1,
      HasDerivAt (fun r => u r * radialMass (fun t => (u t)^q) r)
        (r*(u r)^(q+1)-radialGradientIntegrand u v p q r) r := by
    intro r hr
    have h := (hdu r hr).mul (radialMass_hasDerivAt (radial_source_continuousOn hcu hq.le) hr)
    have he := radial_deriv_eq_of_flux hfu hr
    convert! h using 1
    rw [he, Real.rpow_add (hu r hr), Real.rpow_one]
    dsimp only [radialGradientIntegrand]
    ring
  have hi := radial_energy_integrable hcu hq
  have hgrad : IntervalIntegrable (radialGradientIntegrand u v p q) volume 0 1 :=
    (radialGradientIntegrand_continuousOn hcu hcv hdcu hdcv hp hq hfu hfv).intervalIntegrable_of_Icc
      (by norm_num)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ)≤1)
    (hcu.mul hB) hduB (hi.sub hgrad)
  simp only [Pi.mul_apply, hbu, zero_mul, radialMass, intervalIntegral.integral_same, mul_zero, sub_zero] at h
  rw [intervalIntegral.integral_sub hi hgrad] at h
  exact (sub_eq_zero.mp h).symm


end PlanarRadial

namespace PlanarPDE
open PlanarRadial

/-- The genuine two-dimensional gradient energy equals the source energy.
The center is removed only as a Lebesgue null singleton. -/
theorem Solution.disk_gradient_energy_eq {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 0 < p) (hq : 0 < q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) :
    (∫ x in Metric.ball (0:Plane) 1, ⟪gradient s.u x, gradient s.v x⟫_ℝ) =
      ∫ x in Metric.ball (0:Plane) 1, (s.u x)^(q+1) := by
  have hcu := rayProfile_continuousOn he (by simpa only [unitDisk_closure] using s.continuous_u)
  have hcv := rayProfile_continuousOn he (by simpa only [unitDisk_closure] using s.continuous_v)
  have hdcu : ContinuousOn (deriv (rayProfile s.u e)) (Ico 0 1) := by
    intro r hr
    exact ((rayProfile_contDiffAt he s.smooth_u hr).derivWithin
      (by norm_num : (0:ℕ∞ω)+1 ≤ 2)).continuousAt.continuousWithinAt
  have hdcv : ContinuousOn (deriv (rayProfile s.v e)) (Ico 0 1) := by
    intro r hr
    exact ((rayProfile_contDiffAt he s.smooth_v hr).derivWithin
      (by norm_num : (0:ℕ∞ω)+1 ≤ 2)).continuousAt.continuousWithinAt
  have hdu : ∀ r ∈ Ioo 0 1, HasDerivAt (rayProfile s.u e) (deriv (rayProfile s.u e) r) r := by
    intro r hr
    exact ((rayProfile_contDiffAt he s.smooth_u ⟨hr.1.le, hr.2⟩).differentiableAt (by norm_num)).hasDerivAt
  have hfu := fun r hr => s.disk_flux_u hp.le hru hrv he (r := r) hr
  have hfv := fun r hr => s.disk_flux_v hq.le hru hrv he (r := r) hr
  have hbu := rayProfile_boundary he (by simpa only [unitDisk_frontier] using s.boundary_u)
  have hE := radial_gradient_energy_eq hcu hcv hdcu hdcv hp hq
    (fun r hr => rayProfile_positive he s.positive_u (r := r) hr) hdu hfu hfv hbu
  calc
    _ = ∫ x in Metric.ball (0:Plane) 1,
        deriv (rayProfile s.u e) ‖x‖ * deriv (rayProfile s.v e) ‖x‖ := by
      apply integral_congr_ae
      apply (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr
      filter_upwards [volume.ae_ne (0 : Plane)] with x hx0
      intro hx
      exact disk_radial_gradient_inner he s.smooth_u s.smooth_v hru hrv hx hx0
    _ = 2*Real.pi*(∫ r in 0..1, r * (deriv (rayProfile s.u e) r * deriv (rayProfile s.v e) r)) :=
      disk_integral_norm (fun r => deriv (rayProfile s.u e) r * deriv (rayProfile s.v e) r)
        (r := 1) (by norm_num)
    _ = 2*Real.pi*(∫ r in 0..1, radialGradientIntegrand (rayProfile s.u e) (rayProfile s.v e) p q r) := by
      congr 1
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0:ℝ)≤1)
      intro r hr
      rw [radialGradientIntegrand_eq (hfu r ⟨hr.1.le, hr.2⟩) (hfv r ⟨hr.1.le, hr.2⟩)]
      ring
    _ = 2*Real.pi*radialEnergy (rayProfile s.u e) q := by rw [hE]
    _ = _ := (disk_integral_radial hru he (fun z => z^(q+1)) (r := 1) (by norm_num) le_rfl).symm

end PlanarPDE

#print axioms PlanarRadial.disk_radial_gradient
#print axioms PlanarRadial.disk_radial_gradient_inner
#print axioms PlanarRadial.radial_gradient_energy_eq
#print axioms PlanarPDE.Solution.disk_gradient_energy_eq


