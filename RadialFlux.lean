import DiskSolutionComparison
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Extend

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace PlanarRadial

/-- Actual radial source mass inside radius r, without the angular factor 2π. -/
noncomputable def radialMass (f : ℝ → ℝ) (r : ℝ) : ℝ := ∫ t in 0..r, t * f t

lemma radialMass_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    ContinuousOn (radialMass f) (Icc 0 1) := by
  have h := intervalIntegral.continuousOn_primitive_interval
    (a := (0:ℝ)) (b := (1:ℝ)) (μ := volume)
    (by simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using
      (continuousOn_id.mul hf).integrableOn_Icc)
  convert! h using 1; simp only [uIcc_of_le (by norm_num : (0:ℝ)≤1)]

/-- The radial ODE integrates to the exact flux. Continuity of w' at the
center removes the integration constant; no flux formula is an input. -/
theorem radial_flux_of_ode {w f : ℝ → ℝ}
    (hc : ContinuousOn (deriv w) (Ico 0 1))
    (hd : ∀ r ∈ Ioo 0 1, HasDerivAt (deriv w) (deriv (deriv w) r) r)
    (hf : ContinuousOn f (Icc 0 1))
    (hODE : ∀ r ∈ Ioo 0 1, deriv (deriv w) r + deriv w r / r = -f r)
    {r : ℝ} (hr : r ∈ Ico 0 1) :
    r * deriv w r = -radialMass f r := by
  have hcont : ContinuousOn (fun t => t * deriv w t) (Icc 0 r) :=
    continuousOn_id.mul (hc.mono (fun t ht => ⟨ht.1, ht.2.trans_lt hr.2⟩))
  have hderiv : ∀ t ∈ Ioo 0 r,
      HasDerivAt (fun t => t * deriv w t) (-(t * f t)) t := by
    intro t ht
    have ht1 : t ∈ Ioo 0 1 := ⟨ht.1, ht.2.trans hr.2⟩
    have he := hODE t ht1
    have ht0 : t ≠ 0 := ht.1.ne'
    have hid : deriv w t + t * deriv (deriv w) t = -(t * f t) := by
      field_simp at he
      nlinarith
    convert! (hasDerivAt_id t).mul (hd t ht1) using 1; simp only [one_mul, id_eq]
    exact hid.symm
  have hint : IntervalIntegrable (fun t => -(t * f t)) volume 0 r :=
    ((continuousOn_id.mul hf).neg.mono
      (fun t ht => ⟨ht.1, ht.2.trans hr.2.le⟩)).intervalIntegrable_of_Icc hr.1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 hcont hderiv hint
  simpa only [intervalIntegral.integral_neg, zero_mul, sub_zero, radialMass] using h.symm

/-- Flux identity derived from the actual planar PDE and radial symmetry. -/
theorem disk_radial_flux
    {w : Plane → ℝ} {f : ℝ → ℝ} {e : Plane} (he : ‖e‖ = 1)
    (hC2 : ∀ x ∈ Metric.ball (0 : Plane) 1, ContDiffAt ℝ 2 w x)
    (hrad : RadialOnDisk w) (hf : ContinuousOn f (Icc 0 1))
    (hPDE : ∀ x ∈ Metric.ball (0 : Plane) 1,
      -Laplacian.laplacian w x = f ‖x‖)
    {r : ℝ} (hr : r ∈ Ico 0 1) :
    r * deriv (rayProfile w e) r = -radialMass f r := by
  have hc2 (r) (hr : r ∈ Ico 0 1) := rayProfile_contDiffAt he hC2 hr
  apply radial_flux_of_ode (f := f) _ _ hf _ hr
  · intro r hr
    exact ((hc2 r hr).derivWithin (by norm_num : (0:ℕ∞ω)+1 ≤ 2)).continuousAt.continuousWithinAt
  · intro r hr
    exact (((hc2 r ⟨hr.1.le, hr.2⟩).derivWithin
      (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt (by norm_num)).hasDerivAt
  · intro r hr
    exact radial_ode_of_planar_pde he hC2 hrad hPDE hr


lemma radial_deriv_eq_of_flux {w f : ℝ → ℝ}
    (hflux : ∀ r ∈ Ico 0 1, r * deriv w r = -radialMass f r)
    {r : ℝ} (hr : r ∈ Ioo 0 1) : deriv w r = -radialMass f r / r := by
  apply (eq_div_iff hr.1.ne').mpr
  simpa only [mul_comm] using hflux r ⟨hr.1.le, hr.2⟩

lemma radial_integrand_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) {r : ℝ} (hr : r ∈ Ioc 0 1) :
    ContinuousOn (fun t => radialMass f t / t) (Icc r 1) := by
  apply (radialMass_continuousOn hf |>.mono
    (fun t ht => ⟨hr.1.le.trans ht.1, ht.2⟩)).div continuousOn_id
  intro t ht
  exact ne_of_gt (hr.1.trans_le ht.1)

/-- Boundary-value Green representation, valid through the finite endpoint r=1. -/
theorem radial_green_of_flux {w f : ℝ → ℝ}
    (hc : ContinuousOn w (Icc 0 1))
    (hd : ∀ r ∈ Ioo 0 1, HasDerivAt w (deriv w r) r)
    (hf : ContinuousOn f (Icc 0 1))
    (hflux : ∀ r ∈ Ico 0 1, r * deriv w r = -radialMass f r)
    (hb : w 1 = 0) {r : ℝ} (hr : r ∈ Ioc 0 1) :
    w r = ∫ t in r..1, radialMass f t / t := by
  have hd' : ∀ t ∈ Ioo r 1, HasDerivAt w (-(radialMass f t / t)) t := by
    intro t ht
    have ht1 : t ∈ Ioo 0 1 := ⟨hr.1.trans ht.1, ht.2⟩
    have h := hd t ht1
    rw [radial_deriv_eq_of_flux hflux ht1] at h
    simpa only [neg_div] using h
  have hi : IntervalIntegrable (fun t => -(radialMass f t / t)) volume r 1 :=
    (radial_integrand_continuousOn hf hr).neg.intervalIntegrable_of_Icc hr.2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.2
    (hc.mono (fun t ht => ⟨hr.1.le.trans ht.1, ht.2⟩)) hd' hi
  rw [intervalIntegral.integral_neg, hb, zero_sub] at h
  linarith

/-- The interior radial derivative has the finite left limit prescribed by total source mass. -/
theorem radial_deriv_tendsto_boundary {w f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1))
    (hflux : ∀ r ∈ Ico 0 1, r * deriv w r = -radialMass f r) :
    Tendsto (deriv w) (𝓝[<] 1) (𝓝 (-radialMass f 1)) := by
  have hm : Tendsto (radialMass f) (𝓝[<] 1) (𝓝 (radialMass f 1)) :=
    ((radialMass_continuousOn hf) 1 ⟨by norm_num, le_rfl⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLT (by norm_num : (0:ℝ)<1))
  have hi : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim := hm.neg.div hi (by norm_num : (1:ℝ) ≠ 0)
  simp only [div_one] at hlim
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with r hr
  exact (radial_deriv_eq_of_flux hflux hr).symm

/-- Boundary flux as an actual one-sided derivative. Two-sided regularity outside
the disk is not required or asserted. -/
theorem radial_boundary_hasDerivWithinAt {w f : ℝ → ℝ}
    (hc : ContinuousOn w (Icc 0 1))
    (hd : ∀ r ∈ Ioo 0 1, HasDerivAt w (deriv w r) r)
    (hf : ContinuousOn f (Icc 0 1))
    (hflux : ∀ r ∈ Ico 0 1, r * deriv w r = -radialMass f r) :
    HasDerivWithinAt w (-radialMass f 1) (Iic 1) 1 := by
  apply hasDerivWithinAt_Iic_of_tendsto_deriv
    (s := Ioo 0 1) (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    ((hc 1 ⟨by norm_num, le_rfl⟩).mono Ioo_subset_Icc_self)
    (Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1))
  exact radial_deriv_tendsto_boundary hf hflux


/-- Green representation from the genuine planar PDE. -/
theorem disk_radial_green
    {w : Plane → ℝ} {f : ℝ → ℝ} {e : Plane} (he : ‖e‖ = 1)
    (hc : ContinuousOn w (Metric.closedBall (0 : Plane) 1))
    (hC2 : ∀ x ∈ Metric.ball (0 : Plane) 1, ContDiffAt ℝ 2 w x)
    (hrad : RadialOnDisk w) (hf : ContinuousOn f (Icc 0 1))
    (hb : ∀ x ∈ Metric.sphere (0 : Plane) 1, w x = 0)
    (hPDE : ∀ x ∈ Metric.ball (0 : Plane) 1,
      -Laplacian.laplacian w x = f ‖x‖)
    {r : ℝ} (hr : r ∈ Ioc 0 1) :
    rayProfile w e r = ∫ t in r..1, radialMass f t / t := by
  apply radial_green_of_flux (rayProfile_continuousOn he hc) _ hf
    (fun r hr => disk_radial_flux he hC2 hrad hf hPDE hr)
    (rayProfile_boundary he hb) hr
  intro r hr
  exact ((rayProfile_contDiffAt he hC2 ⟨hr.1.le, hr.2⟩).differentiableAt (by norm_num)).hasDerivAt

/-- Finite boundary flux from the genuine planar PDE. -/
theorem disk_radial_boundary_flux
    {w : Plane → ℝ} {f : ℝ → ℝ} {e : Plane} (he : ‖e‖ = 1)
    (hc : ContinuousOn w (Metric.closedBall (0 : Plane) 1))
    (hC2 : ∀ x ∈ Metric.ball (0 : Plane) 1, ContDiffAt ℝ 2 w x)
    (hrad : RadialOnDisk w) (hf : ContinuousOn f (Icc 0 1))
    (hPDE : ∀ x ∈ Metric.ball (0 : Plane) 1,
      -Laplacian.laplacian w x = f ‖x‖) :
    HasDerivWithinAt (rayProfile w e) (-radialMass f 1) (Iic 1) 1 := by
  apply radial_boundary_hasDerivWithinAt (rayProfile_continuousOn he hc) _ hf
    (fun r hr => disk_radial_flux he hC2 hrad hf hPDE hr)
  intro r hr
  exact ((rayProfile_contDiffAt he hC2 ⟨hr.1.le, hr.2⟩).differentiableAt (by norm_num)).hasDerivAt

end PlanarRadial

namespace PlanarPDE
open PlanarRadial

lemma Solution.disk_source_profile_continuous_u {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 0 ≤ p) {e : Plane} (he : ‖e‖ = 1) :
    ContinuousOn (fun r => (rayProfile s.v e r)^p) (Icc 0 1) :=
  (rayProfile_continuousOn he (by simpa only [unitDisk_closure] using s.continuous_v)).rpow_const
    (fun _ _ => Or.inr hp)

theorem Solution.disk_flux_u {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 0 ≤ p) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) {r : ℝ} (hr : r ∈ Ico 0 1) :
    r * deriv (rayProfile s.u e) r = -radialMass (fun t => (rayProfile s.v e t)^p) r := by
  apply disk_radial_flux he s.smooth_u hru (s.disk_source_profile_continuous_u hp he) _ hr
  intro x hx
  rw [s.equation_u x hx, radial_eq_rayProfile hrv he hx]

theorem Solution.disk_green_u {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 0 ≤ p) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) {r : ℝ} (hr : r ∈ Ioc 0 1) :
    rayProfile s.u e r = ∫ t in r..1, radialMass (fun t => (rayProfile s.v e t)^p) t / t := by
  apply disk_radial_green he (by simpa only [unitDisk_closure] using s.continuous_u)
    s.smooth_u hru (s.disk_source_profile_continuous_u hp he)
    (by simpa only [unitDisk_frontier] using s.boundary_u) _ hr
  intro x hx
  rw [s.equation_u x hx, radial_eq_rayProfile hrv he hx]

theorem Solution.disk_boundary_flux_u {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 0 ≤ p) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) :
    HasDerivWithinAt (rayProfile s.u e)
      (-radialMass (fun t => (rayProfile s.v e t)^p) 1) (Iic 1) 1 := by
  apply disk_radial_boundary_flux he (by simpa only [unitDisk_closure] using s.continuous_u)
    s.smooth_u hru (s.disk_source_profile_continuous_u hp he)
  intro x hx
  rw [s.equation_u x hx, radial_eq_rayProfile hrv he hx]

theorem Solution.disk_flux_v {p q : ℝ} (s : Solution unitDisk p q)
    (hq : 0 ≤ q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) {r : ℝ} (hr : r ∈ Ico 0 1) :
    r * deriv (rayProfile s.v e) r = -radialMass (fun t => (rayProfile s.u e t)^q) r :=
  s.exchange.disk_flux_u hq hrv hru he hr

theorem Solution.disk_green_v {p q : ℝ} (s : Solution unitDisk p q)
    (hq : 0 ≤ q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) {r : ℝ} (hr : r ∈ Ioc 0 1) :
    rayProfile s.v e r = ∫ t in r..1, radialMass (fun t => (rayProfile s.u e t)^q) t / t :=
  s.exchange.disk_green_u hq hrv hru he hr

theorem Solution.disk_boundary_flux_v {p q : ℝ} (s : Solution unitDisk p q)
    (hq : 0 ≤ q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) :
    HasDerivWithinAt (rayProfile s.v e)
      (-radialMass (fun t => (rayProfile s.u e t)^q) 1) (Iic 1) 1 :=
  s.exchange.disk_boundary_flux_u hq hrv hru he

end PlanarPDE

#print axioms PlanarRadial.disk_radial_flux
#print axioms PlanarRadial.disk_radial_green
#print axioms PlanarRadial.disk_radial_boundary_flux
#print axioms PlanarPDE.Solution.disk_flux_u
#print axioms PlanarPDE.Solution.disk_green_u
#print axioms PlanarPDE.Solution.disk_boundary_flux_u
#print axioms PlanarPDE.Solution.disk_flux_v
#print axioms PlanarPDE.Solution.disk_green_v
#print axioms PlanarPDE.Solution.disk_boundary_flux_v
