import RadialGreenMoment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace PlanarRadial

def radialEnergy (w : ℝ → ℝ) (m : ℝ) : ℝ :=
  ∫ r in 0..1, r * (w r)^(m+1)

def radialPohozaev (u v : ℝ → ℝ) (p q r : ℝ) : ℝ :=
  radialMass (fun t => (v t)^p) r * radialMass (fun t => (u t)^q) r +
    r^2 * ((u r)^(q+1)/(q+1) + (v r)^(p+1)/(p+1))

lemma radial_source_continuousOn {w : ℝ → ℝ} {m : ℝ}
    (hc : ContinuousOn w (Icc 0 1)) (hm : 0 ≤ m) :
    ContinuousOn (fun r => (w r)^m) (Icc 0 1) := hc.rpow_const (fun _ _ => Or.inr hm)

lemma radial_energy_integrable {w : ℝ → ℝ} {m : ℝ}
    (hc : ContinuousOn w (Icc 0 1)) (hm : 0 < m) :
    IntervalIntegrable (fun r => r * (w r)^(m+1)) volume 0 1 :=
  (continuousOn_id.mul (radial_source_continuousOn hc (by linarith))).intervalIntegrable_of_Icc
    (by norm_num)

/-- The integration-by-parts derivative producing equality of the two source energies. -/
lemma radial_energy_difference_hasDerivAt {u v : ℝ → ℝ} {p q r : ℝ}
    (hcu : ContinuousOn u (Icc 0 1)) (hcv : ContinuousOn v (Icc 0 1))
    (hp : 0 < p) (hq : 0 < q) (hr : r ∈ Ioo 0 1)
    (hu : 0 < u r) (hv : 0 < v r)
    (hdu : HasDerivAt u (deriv u r) r) (hdv : HasDerivAt v (deriv v r) r)
    (hfu : r * deriv u r = -radialMass (fun t => (v t)^p) r)
    (hfv : r * deriv v r = -radialMass (fun t => (u t)^q) r) :
    HasDerivAt (fun t => u t * radialMass (fun z => (u z)^q) t -
      v t * radialMass (fun z => (v z)^p) t)
      (r * (u r)^(q+1) - r * (v r)^(p+1)) r := by
  have hA := radialMass_hasDerivAt (radial_source_continuousOn hcv hp.le) hr
  have hB := radialMass_hasDerivAt (radial_source_continuousOn hcu hq.le) hr
  have h := (hdu.mul hB).sub (hdv.mul hA)
  have heu : radialMass (fun t => (v t)^p) r = -(r * deriv u r) := by linarith
  have hev : radialMass (fun t => (u t)^q) r = -(r * deriv v r) := by linarith
  convert! h using 1
  rw [heu, hev, Real.rpow_add hu, Real.rpow_add hv, Real.rpow_one, Real.rpow_one]
  ring

/-- Differential Pohozaev identity in a form continuous at both disk endpoints. -/
lemma radial_pohozaev_hasDerivAt {u v : ℝ → ℝ} {p q r : ℝ}
    (hcu : ContinuousOn u (Icc 0 1)) (hcv : ContinuousOn v (Icc 0 1))
    (hp : 0 < p) (hq : 0 < q) (hr : r ∈ Ioo 0 1)
    (hu : 0 < u r) (hv : 0 < v r)
    (hdu : HasDerivAt u (deriv u r) r) (hdv : HasDerivAt v (deriv v r) r)
    (hfu : r * deriv u r = -radialMass (fun t => (v t)^p) r)
    (hfv : r * deriv v r = -radialMass (fun t => (u t)^q) r) :
    HasDerivAt (radialPohozaev u v p q)
      (2*r*((u r)^(q+1)/(q+1) + (v r)^(p+1)/(p+1))) r := by
  have hA := radialMass_hasDerivAt (radial_source_continuousOn hcv hp.le) hr
  have hB := radialMass_hasDerivAt (radial_source_continuousOn hcu hq.le) hr
  have hU := (hdu.rpow_const (p := q+1) (Or.inl hu.ne')).div_const (q+1)
  have hV := (hdv.rpow_const (p := p+1) (Or.inl hv.ne')).div_const (p+1)
  have h := (hA.mul hB).add (((hasDerivAt_id r).pow 2).mul (hU.add hV))
  have heu : radialMass (fun t => (v t)^p) r = -(r * deriv u r) := by linarith
  have hev : radialMass (fun t => (u t)^q) r = -(r * deriv v r) := by linarith
  have hp1 : p+1 ≠ 0 := by linarith
  have hq1 : q+1 ≠ 0 := by linarith
  convert! h using 1
  dsimp only [Pi.add_apply, Pi.pow_apply, id_eq]
  simp only [heu, hev, add_sub_cancel_right, pow_one, mul_one, Nat.reduceSub]
  field_simp [hp1, hq1]
  ring

lemma radialPohozaev_continuousOn {u v : ℝ → ℝ} {p q : ℝ}
    (hcu : ContinuousOn u (Icc 0 1)) (hcv : ContinuousOn v (Icc 0 1))
    (hp : 0 < p) (hq : 0 < q) : ContinuousOn (radialPohozaev u v p q) (Icc 0 1) := by
  exact ((radialMass_continuousOn (radial_source_continuousOn hcv hp.le)).mul
    (radialMass_continuousOn (radial_source_continuousOn hcu hq.le))).add
      ((continuousOn_id.pow 2).mul
        (((radial_source_continuousOn hcu (by linarith : 0≤q+1)).div_const (q+1)).add
          ((radial_source_continuousOn hcv (by linarith : 0≤p+1)).div_const (p+1))))

lemma radialPohozaev_eq_deriv_bracket {u v : ℝ → ℝ} {p q r : ℝ}
    (hfu : r * deriv u r = -radialMass (fun t => (v t)^p) r)
    (hfv : r * deriv v r = -radialMass (fun t => (u t)^q) r) :
    radialPohozaev u v p q r = r^2 * deriv u r * deriv v r +
      r^2*((u r)^(q+1)/(q+1) + (v r)^(p+1)/(p+1)) := by
  have heu : radialMass (fun t => (v t)^p) r = -(r * deriv u r) := by linarith
  have hev : radialMass (fun t => (u t)^q) r = -(r * deriv v r) := by linarith
  simp only [radialPohozaev, heu, hev]
  ring


/-- Equality of the actual one-dimensional source energies, obtained by
integrating the energy-difference derivative with its zero endpoint values. -/
theorem radial_source_energy_eq {u v : ℝ → ℝ} {p q : ℝ}
    (hcu : ContinuousOn u (Icc 0 1)) (hcv : ContinuousOn v (Icc 0 1))
    (hp : 0 < p) (hq : 0 < q)
    (hu : ∀ r ∈ Ioo 0 1, 0 < u r) (hv : ∀ r ∈ Ioo 0 1, 0 < v r)
    (hdu : ∀ r ∈ Ioo 0 1, HasDerivAt u (deriv u r) r)
    (hdv : ∀ r ∈ Ioo 0 1, HasDerivAt v (deriv v r) r)
    (hfu : ∀ r ∈ Ico 0 1, r * deriv u r = -radialMass (fun t => (v t)^p) r)
    (hfv : ∀ r ∈ Ico 0 1, r * deriv v r = -radialMass (fun t => (u t)^q) r)
    (hbu : u 1 = 0) (hbv : v 1 = 0) : radialEnergy u q = radialEnergy v p := by
  have hA := radialMass_continuousOn (radial_source_continuousOn hcv hp.le)
  have hB := radialMass_continuousOn (radial_source_continuousOn hcu hq.le)
  have hGcont := (hcu.mul hB).sub (hcv.mul hA)
  have hiu := radial_energy_integrable hcu hq
  have hiv := radial_energy_integrable hcv hp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ)≤1)
    hGcont (fun r hr => radial_energy_difference_hasDerivAt hcu hcv hp hq hr
      (hu r hr) (hv r hr) (hdu r hr) (hdv r hr)
      (hfu r ⟨hr.1.le, hr.2⟩) (hfv r ⟨hr.1.le, hr.2⟩)) (hiu.sub hiv)
  simp only [hbu, hbv, zero_mul, sub_zero, Pi.sub_apply, Pi.mul_apply, radialMass,
    intervalIntegral.integral_same, mul_zero] at h
  rw [intervalIntegral.integral_sub hiu hiv] at h
  exact sub_eq_zero.mp h

/-- Integrated radial Pohozaev identity, derived from the differential identity
and finite endpoint values. No energy identity is assumed. -/
theorem radial_pohozaev_integral {u v : ℝ → ℝ} {p q : ℝ}
    (hcu : ContinuousOn u (Icc 0 1)) (hcv : ContinuousOn v (Icc 0 1))
    (hp : 0 < p) (hq : 0 < q)
    (hu : ∀ r ∈ Ioo 0 1, 0 < u r) (hv : ∀ r ∈ Ioo 0 1, 0 < v r)
    (hdu : ∀ r ∈ Ioo 0 1, HasDerivAt u (deriv u r) r)
    (hdv : ∀ r ∈ Ioo 0 1, HasDerivAt v (deriv v r) r)
    (hfu : ∀ r ∈ Ico 0 1, r * deriv u r = -radialMass (fun t => (v t)^p) r)
    (hfv : ∀ r ∈ Ico 0 1, r * deriv v r = -radialMass (fun t => (u t)^q) r)
    (hbu : u 1 = 0) (hbv : v 1 = 0) :
    radialMass (fun t => (v t)^p) 1 * radialMass (fun t => (u t)^q) 1 =
      2 * (radialEnergy u q / (q+1) + radialEnergy v p / (p+1)) := by
  have hiu := radial_energy_integrable hcu hq
  have hiv := radial_energy_integrable hcv hp
  have hi : IntervalIntegrable
      (fun r => 2*r*((u r)^(q+1)/(q+1) + (v r)^(p+1)/(p+1))) volume 0 1 := by
    have he : (fun r => 2*r*((u r)^(q+1)/(q+1) + (v r)^(p+1)/(p+1))) =
        (fun r => (2/(q+1))*(r*(u r)^(q+1)) + (2/(p+1))*(r*(v r)^(p+1))) := by
      funext r
      ring
    rw [he]
    exact (hiu.const_mul (2/(q+1))).add (hiv.const_mul (2/(p+1)))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ)≤1)
    (radialPohozaev_continuousOn hcu hcv hp hq)
    (fun r hr => radial_pohozaev_hasDerivAt hcu hcv hp hq hr
      (hu r hr) (hv r hr) (hdu r hr) (hdv r hr)
      (hfu r ⟨hr.1.le, hr.2⟩) (hfv r ⟨hr.1.le, hr.2⟩)) hi
  have hp1 : p+1 ≠ 0 := by linarith
  have hq1 : q+1 ≠ 0 := by linarith
  simp only [radialPohozaev, hbu, hbv, Real.zero_rpow hp1, Real.zero_rpow hq1,
    zero_div, add_zero, mul_zero, one_pow, zero_pow (by norm_num : (2:ℕ)≠0),
    radialMass, intervalIntegral.integral_same, zero_mul, sub_zero] at h
  have he : (∫ r in 0..1, 2*r*((u r)^(q+1)/(q+1) + (v r)^(p+1)/(p+1))) =
      2 * (radialEnergy u q / (q+1) + radialEnergy v p / (p+1)) := by
    calc
      _ = ∫ r in 0..1, (2/(q+1))*(r*(u r)^(q+1)) + (2/(p+1))*(r*(v r)^(p+1)) := by
        apply intervalIntegral.integral_congr
        intro r _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hiu.const_mul _) (hiv.const_mul _)]
        simp only [intervalIntegral.integral_const_mul, radialEnergy]
        ring
  exact h.symm.trans he


end PlanarRadial

namespace PlanarPDE
open PlanarRadial

/-- Actual PDE instance of the pointwise Pohozaev differential identity. -/
theorem Solution.disk_pohozaev_hasDerivAt {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 0 < p) (hq : 0 < q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (radialPohozaev (rayProfile s.u e) (rayProfile s.v e) p q)
      (2*r*((rayProfile s.u e r)^(q+1)/(q+1) + (rayProfile s.v e r)^(p+1)/(p+1))) r := by
  apply radial_pohozaev_hasDerivAt
    (rayProfile_continuousOn he (by simpa only [unitDisk_closure] using s.continuous_u))
    (rayProfile_continuousOn he (by simpa only [unitDisk_closure] using s.continuous_v))
    hp hq hr (rayProfile_positive he s.positive_u hr) (rayProfile_positive he s.positive_v hr)
    (((rayProfile_contDiffAt he s.smooth_u ⟨hr.1.le, hr.2⟩).differentiableAt (by norm_num)).hasDerivAt)
    (((rayProfile_contDiffAt he s.smooth_v ⟨hr.1.le, hr.2⟩).differentiableAt (by norm_num)).hasDerivAt)
    (s.disk_flux_u hp.le hru hrv he ⟨hr.1.le, hr.2⟩)
    (s.disk_flux_v hq.le hru hrv he ⟨hr.1.le, hr.2⟩)

/-- The literal derivative bracket in the manuscript is equal to the mass-form
bracket on every interior neighborhood, so it has the stated derivative. -/
theorem Solution.disk_pohozaev_derivative_bracket {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 0 < p) (hq : 0 < q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (fun t => t^2 * deriv (rayProfile s.u e) t * deriv (rayProfile s.v e) t +
      t^2*((rayProfile s.u e t)^(q+1)/(q+1) + (rayProfile s.v e t)^(p+1)/(p+1)))
      (2*r*((rayProfile s.u e r)^(q+1)/(q+1) + (rayProfile s.v e r)^(p+1)/(p+1))) r := by
  apply (s.disk_pohozaev_hasDerivAt hp hq hru hrv he hr).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  exact (radialPohozaev_eq_deriv_bracket
    (s.disk_flux_u hp.le hru hrv he ⟨ht.1.le, ht.2⟩)
    (s.disk_flux_v hq.le hru hrv he ⟨ht.1.le, ht.2⟩)).symm

/-- Source-energy equality and radial Pohozaev relation from the actual PDE.
The planar angular factor 2π is supplied separately by polar integration. -/
theorem Solution.disk_radial_energy_pohozaev {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 0 < p) (hq : 0 < q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) :
    radialEnergy (rayProfile s.u e) q = radialEnergy (rayProfile s.v e) p ∧
    radialMass (fun t => (rayProfile s.v e t)^p) 1 *
      radialMass (fun t => (rayProfile s.u e t)^q) 1 =
        2 * (1/(p+1) + 1/(q+1)) * radialEnergy (rayProfile s.u e) q := by
  have hcu := rayProfile_continuousOn he (by simpa only [unitDisk_closure] using s.continuous_u)
  have hcv := rayProfile_continuousOn he (by simpa only [unitDisk_closure] using s.continuous_v)
  have hu := fun r hr => rayProfile_positive he s.positive_u (r := r) hr
  have hv := fun r hr => rayProfile_positive he s.positive_v (r := r) hr
  have hdu : ∀ r ∈ Ioo 0 1, HasDerivAt (rayProfile s.u e) (deriv (rayProfile s.u e) r) r := by
    intro r hr
    exact ((rayProfile_contDiffAt he s.smooth_u ⟨hr.1.le, hr.2⟩).differentiableAt (by norm_num)).hasDerivAt
  have hdv : ∀ r ∈ Ioo 0 1, HasDerivAt (rayProfile s.v e) (deriv (rayProfile s.v e) r) r := by
    intro r hr
    exact ((rayProfile_contDiffAt he s.smooth_v ⟨hr.1.le, hr.2⟩).differentiableAt (by norm_num)).hasDerivAt
  have hfu := fun r hr => s.disk_flux_u hp.le hru hrv he (r := r) hr
  have hfv := fun r hr => s.disk_flux_v hq.le hru hrv he (r := r) hr
  have hbu := rayProfile_boundary he (by simpa only [unitDisk_frontier] using s.boundary_u)
  have hbv := rayProfile_boundary he (by simpa only [unitDisk_frontier] using s.boundary_v)
  have hE := radial_source_energy_eq hcu hcv hp hq hu hv hdu hdv hfu hfv hbu hbv
  have hP := radial_pohozaev_integral hcu hcv hp hq hu hv hdu hdv hfu hfv hbu hbv
  refine ⟨hE, ?_⟩
  rw [← hE] at hP
  calc
    _ = _ := hP
    _ = _ := by ring

/-- Exact equality of the two radial source-energy integrals. -/
theorem Solution.disk_radial_source_energy_eq {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 0 < p) (hq : 0 < q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) :
    (∫ r in 0..1, r * (rayProfile s.u e r)^(q+1)) =
      ∫ r in 0..1, r * (rayProfile s.v e r)^(p+1) :=
  (s.disk_radial_energy_pohozaev hp hq hru hrv he).1

end PlanarPDE

#print axioms PlanarRadial.radial_energy_difference_hasDerivAt
#print axioms PlanarRadial.radial_pohozaev_hasDerivAt
#print axioms PlanarRadial.radial_source_energy_eq
#print axioms PlanarRadial.radial_pohozaev_integral
#print axioms PlanarPDE.Solution.disk_pohozaev_derivative_bracket
#print axioms PlanarPDE.Solution.disk_radial_energy_pohozaev
#print axioms PlanarPDE.Solution.disk_radial_source_energy_eq
