import RadialGradientEnergy
import DiskTorsion

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory InnerProductSpace PlanarRadial
open scoped Topology
noncomputable section

namespace PlanarPDE

/-- The actual common two-dimensional energy and Pohozaev mass identity. -/
theorem Solution.disk_energy_pohozaev {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 0 < p) (hq : 0 < q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) :
    (∫ x in Metric.ball (0:Plane) 1, (s.u x)^(q+1)) =
      (∫ x in Metric.ball (0:Plane) 1, (s.v x)^(p+1)) ∧
    (∫ x in Metric.ball (0:Plane) 1, (s.u x)^(q+1)) =
      (∫ x in Metric.ball (0:Plane) 1, ⟪gradient s.u x, gradient s.v x⟫_ℝ) ∧
    radialMass (fun r => (rayProfile s.v e r)^p) 1 *
      radialMass (fun r => (rayProfile s.u e r)^q) 1 =
      ((1/(p+1) + 1/(q+1))/Real.pi) * (∫ x in Metric.ball (0:Plane) 1, (s.u x)^(q+1)) := by
  have hP := s.disk_radial_energy_pohozaev hp hq hru hrv he
  have hEu := disk_integral_radial hru he (fun z => z^(q+1)) (r := 1) (by norm_num) le_rfl
  have hEv := disk_integral_radial hrv he (fun z => z^(p+1)) (r := 1) (by norm_num) le_rfl
  refine ⟨?_, (s.disk_gradient_energy_eq hp hq hru hrv he).symm, ?_⟩
  · rw [hEu, hEv]
    exact congrArg (fun z => 2*Real.pi*z) hP.1
  · rw [hP.2, hEu]
    dsimp only [radialEnergy, radialMass]
    field_simp [Real.pi_ne_zero]


lemma Solution.disk_source_mass_pos {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 0 < p) (hq : 0 < q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) :
    0 < radialMass (fun r => (rayProfile s.v e r)^p) 1 ∧
      0 < radialMass (fun r => (rayProfile s.u e r)^q) 1 := by
  have hU := (s.disk_power_tail_u hp.le hq (ε := 1/2) (by norm_num) (by norm_num) hru hrv).1
  have hV := (s.disk_power_tail_v hq.le hp (ε := 1/2) (by norm_num) (by norm_num) hru hrv).1
  rw [disk_integral_radial hru he (fun z => z^q) (r := 1) (by norm_num) le_rfl] at hU
  rw [disk_integral_radial hrv he (fun z => z^p) (r := 1) (by norm_num) le_rfl] at hV
  exact ⟨(mul_pos_iff_of_pos_left (by positivity : 0<2*Real.pi)).mp hV,
    (mul_pos_iff_of_pos_left (by positivity : 0<2*Real.pi)).mp hU⟩

lemma Solution.disk_energy_pos {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 0 < p) (hq : 0 < q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v) :
    0 < ∫ x in Metric.ball (0:Plane) 1, (s.u x)^(q+1) :=
  (s.disk_power_tail_u hp.le (by linarith : 0<q+1)
    (ε := 1/2) (by norm_num) (by norm_num) hru hrv).1

lemma Solution.disk_gradient_integrable {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 0 < p) (hq : 0 < q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) :
    IntegrableOn (fun x => ⟪gradient s.u x, gradient s.v x⟫_ℝ) (Metric.ball (0:Plane) 1) := by
  apply Integrable.of_integral_ne_zero
  rw [s.disk_gradient_energy_eq hp hq hru hrv he]
  exact (s.disk_energy_pos hp hq hru hrv).ne'

/-- Elementary energy upper bound from the actual center maximum. -/
lemma Solution.disk_energy_le_center_mass {p q : ℝ} (s : Solution unitDisk p q)
    (hq : 0 < q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) :
    (∫ x in Metric.ball (0:Plane) 1, (s.u x)^(q+1)) ≤
      2*Real.pi*(s.u 0)*radialMass (fun r => (rayProfile s.u e r)^q) 1 := by
  have hc : ContinuousOn s.u (Metric.closedBall (0:Plane) 1) :=
    by simpa only [unitDisk_closure] using s.continuous_u
  have hi1 := disk_power_integrable (by linarith : 0<q+1) hc
  have hi2 := (disk_power_integrable hq hc).const_mul (s.u 0)
  have h := setIntegral_mono_on hi1 hi2 Metric.isOpen_ball.measurableSet (fun x hx => ?_)
  · rw [integral_const_mul, disk_integral_radial hru he (fun z => z^q)
      (r := 1) (by norm_num) le_rfl] at h
    convert! h using 1; ring
  · rw [Real.rpow_add (s.positive_u x hx), Real.rpow_one]
    have hu : s.u x ≤ s.u 0 := by
      rw [← s.disk_peak_at_center_u hru hrv]
      exact le_peak unitDisk s.continuous_u (subset_closure hx)
    nlinarith [mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg (s.positive_u x hx).le q)]

/-- All three physical-flux/energy upper bounds in Lemma 6.7. -/
theorem Solution.disk_physical_flux_upper {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 0 < p) (hq : 0 < q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) :
    radialMass (fun r => (rayProfile s.v e r)^p) 1 ≤ 2*(s.u 0)*(1/(p+1)+1/(q+1)) ∧
    radialMass (fun r => (rayProfile s.u e r)^q) 1 ≤ 2*(s.v 0)*(1/(p+1)+1/(q+1)) ∧
    (∫ x in Metric.ball (0:Plane) 1, (s.u x)^(q+1)) ≤
      4*Real.pi*(s.u 0)*(s.v 0)*(1/(p+1)+1/(q+1)) := by
  let A := radialMass (fun r => (rayProfile s.v e r)^p) 1
  let B := radialMass (fun r => (rayProfile s.u e r)^q) 1
  let D := 1/(p+1)+1/(q+1)
  have hmass := s.disk_source_mass_pos hp hq hru hrv he
  have hD : 0 ≤ D/Real.pi := by dsimp [D]; positivity
  have hE := s.disk_energy_pohozaev hp hq hru hrv he
  have hU := s.disk_energy_le_center_mass hq hru hrv he
  have hV := s.exchange.disk_energy_le_center_mass hp hrv hru he
  have hA : A ≤ 2*(s.u 0)*D := by
    apply le_of_mul_le_mul_right (a := B) _ hmass.2
    calc
      A*B = (D/Real.pi)*(∫ x in Metric.ball (0:Plane) 1, (s.u x)^(q+1)) := hE.2.2
      _ ≤ (D/Real.pi)*(2*Real.pi*(s.u 0)*B) := mul_le_mul_of_nonneg_left hU hD
      _ = (2*(s.u 0)*D)*B := by field_simp [Real.pi_ne_zero]
  have hB : B ≤ 2*(s.v 0)*D := by
    apply le_of_mul_le_mul_right (a := A) _ hmass.1
    calc
      B*A = (D/Real.pi)*(∫ x in Metric.ball (0:Plane) 1, (s.v x)^(p+1)) := by
        rw [mul_comm]
        exact hE.2.2.trans (congrArg (fun z => (D/Real.pi)*z) hE.1)
      _ ≤ (D/Real.pi)*(2*Real.pi*(s.v 0)*A) := mul_le_mul_of_nonneg_left hV hD
      _ = (2*(s.v 0)*D)*A := by field_simp [Real.pi_ne_zero]
  refine ⟨hA, hB, ?_⟩
  calc
    _ ≤ 2*Real.pi*(s.u 0)*B := hU
    _ ≤ 2*Real.pi*(s.u 0)*(2*(s.v 0)*D) := by
      apply mul_le_mul_of_nonneg_left hB
      have hu0 := s.positive_u 0 (by simp [unitDisk])
      positivity
    _ = _ := by ring


/-- Manuscript Lemma 6.7: actual planar common energy, mass Pohozaev identity,
and the three physical flux bounds, with no assumed comparison or energy conclusions. -/
theorem Solution.disk_physical_fluxes {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 1 < p) (hq : 1 < q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) :
    let M := s.u 0
    let N := s.v 0
    let A := radialMass (fun r => (rayProfile s.v e r)^p) 1
    let B := radialMass (fun r => (rayProfile s.u e r)^q) 1
    let D := 1/(p+1)+1/(q+1)
    let E := ∫ x in Metric.ball (0:Plane) 1, (s.u x)^(q+1)
    E = (∫ x in Metric.ball (0:Plane) 1, (s.v x)^(p+1)) ∧
    E = (∫ x in Metric.ball (0:Plane) 1, ⟪gradient s.u x, gradient s.v x⟫_ℝ) ∧
    A*B = (D/Real.pi)*E ∧ A ≤ 2*M*D ∧ B ≤ 2*N*D ∧ E ≤ 4*Real.pi*M*N*D := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hE := s.disk_energy_pohozaev hp0 hq0 hru hrv he
  have hB := s.disk_physical_flux_upper hp0 hq0 hru hrv he
  exact ⟨hE.1, hE.2.1, hE.2.2, hB.1, hB.2.1, hB.2.2⟩

end PlanarPDE

#print axioms PlanarPDE.Solution.disk_energy_pohozaev
#print axioms PlanarPDE.Solution.disk_gradient_integrable
#print axioms PlanarPDE.Solution.disk_physical_flux_upper
#print axioms PlanarPDE.Solution.disk_physical_fluxes
