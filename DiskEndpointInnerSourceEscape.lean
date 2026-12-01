import DiskEndpointInnerPhysicalDensity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner
local notation "E" => PlanarPDE.Plane

theorem actual_centralA_tendsto_infty (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop) :
    Tendsto (fun n => centralA (z n)) atTop atTop := by
  have hi := actual_central_endpoint_inputs z hp hq hr
  have ha : Tendsto (fun n => exponentP (z n)*physicalMassA (z n)/centerM (z n)) atTop (𝓝 2) := by
    have hh := hi.2.1.div hi.1 one_ne_zero
    change Tendsto (fun n => exponentP (z n)*physicalMassA (z n)/centerM (z n)) atTop (𝓝 (2/1)) at hh
    simpa only [div_one] using hh
  have ht := hr.atTop_mul_pos (by norm_num : (0:ℝ)<2) ha
  apply ht.congr
  intro n
  rw [(actual_central_fluxes (z n)).1]
  have hp0 : 0 < exponentP (z n) := zero_lt_one.trans (z n).2.1
  field_simp

theorem central_first_local_mass_bound (z : Exponents) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ radialMass (fun r => powerSource (exponentP z) (centralW z r)) R ∧
    radialMass (fun r => powerSource (exponentP z) (centralW z r)) R ≤ R^2/2 := by
  have hc := (powerSource_continuous (zero_lt_one.trans z.2.1)).comp_continuousOn
    (actualNormalizedSolution z).equation_w.continuous
  constructor
  · exact intervalIntegral.integral_nonneg hR (fun r hr => mul_nonneg hr.1 (powerSource_nonneg _ _))
  · calc
      _ ≤ ∫r in 0..R,r*(1:ℝ) := by
        have hi : IntervalIntegrable (fun r => r*powerSource (exponentP z) (centralW z r)) volume 0 R :=
          ContinuousOn.intervalIntegrable_of_Icc hR ((continuousOn_id.mul hc).mono (fun _ hr => hr.1))
        have hj : IntervalIntegrable (fun r : ℝ => r*(1:ℝ)) volume 0 R := by
          simp only [mul_one]
          exact continuous_id.intervalIntegrable (μ:=volume) 0 R
        apply intervalIntegral.integral_mono_on hR hi hj
        intro r hr
        apply mul_le_mul_of_nonneg_left _ hr.1
        exact (powerSource_le_exp (zero_lt_one.trans z.2.1) _).trans
          (Real.exp_le_one_iff.mpr ((actualNormalizedSolution z).central_bounds (centralTau_pos z).le r hr.1).2)
      _ = R^2/2 := by simp [integral_id]

theorem actual_radial_source_escape (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n => radialMass (fun r => powerSource (exponentP (z n)) (centralW (z n) r)) R/centralA (z n))
      atTop (𝓝 0) := by
  have hA := actual_centralA_tendsto_infty z hp hq hr
  have ht : Tendsto (fun n => (R^2/2)/centralA (z n)) atTop (𝓝 (0:ℝ)) := by
    have hh := (tendsto_inv_atTop_zero.comp hA).const_mul (R^2/2)
    change Tendsto (fun n => (R^2/2)*(centralA (z n))⁻¹) atTop (𝓝 ((R^2/2)*0)) at hh
    change Tendsto (fun n => (R^2/2)*(centralA (z n))⁻¹) atTop (𝓝 (0:ℝ))
    simpa only [mul_zero] using hh
  apply squeeze_zero' ?_ ?_ ht
  · filter_upwards [hA.eventually_gt_atTop 0] with n hn
    exact div_nonneg (central_first_local_mass_bound (z n) hR).1 hn.le
  · filter_upwards [hA.eventually_gt_atTop 0] with n hn
    exact div_le_div_of_nonneg_right (central_first_local_mass_bound (z n) hR).2 hn.le

theorem actual_local_first_flux (z : Exponents) {R : ℝ}
    (hR : 0 ≤ R) (hεR : centralScale z*R ≤ 1) :
    radialMass (fun r => powerSource (exponentP z) (centralW z r)) R =
      (exponentQ z/centerM z)*radialMass (fun r => (selectedProfileV z r)^(exponentP z)) (centralScale z*R) := by
  have hε := centralScale_pos z
  have hp := (selected_equations z).1.flux (mul_nonneg hε.le hR)
  rw [PlanarPDE.DiskAllPath.radial_negative_source_mass
    (fun r hr => (PlanarPDE.DiskAllPath.selected_sources_closed z hr).1) (mul_nonneg hε.le hR) hεR] at hp
  have hc : RegularEquation (fun r => -(actualNormalizedSolution z).z r)
      (fun r => -(actualNormalizedSolution z).dz r)
      (fun r => powerSource (exponentP z) (centralW z r)) := by
    simpa only [neg_neg,actualNormalizedSolution] using (actualNormalizedSolution z).equation_z.neg
  have hflux := hc.flux hR
  change R*(-((exponentQ z/centerM z)*centralScale z*selectedSlopeU z (centralScale z*R))) = _ at hflux
  rw [←hflux]
  calc
    _ = -(exponentQ z/centerM z)*((centralScale z*R)*selectedSlopeU z (centralScale z*R)) := by ring
    _ = _ := by rw [hp]; ring

theorem physical_first_mass_ratio (z : Exponents)
    (S : PlanarPDE.Solution PlanarPDE.unitDisk (exponentP z) (exponentQ z))
    {R : ℝ} (hR : 0 ≤ R) (hεR : centralScale z*R ≤ 1) :
    (∫x in Metric.ball (0:E) (centralScale z*R),(S.v x)^(exponentP z))/
      (∫x in PlanarPDE.unitDisk.region,(S.v x)^(exponentP z)) =
    radialMass (fun r => powerSource (exponentP z) (centralW z r)) R/centralA z := by
  have heq := PlanarPDE.DiskAllPositive.actual_solution_eq_selected z.2.1 z.2.2 S
  have hm : (∫x in Metric.ball (0:E) (centralScale z*R),(S.v x)^(exponentP z)) =
      2*Real.pi*radialMass (fun r => (selectedProfileV z r)^(exponentP z)) (centralScale z*R) := by
    unfold radialMass
    rw [←PlanarPDE.disk_integral_norm (fun r => (selectedProfileV z r)^(exponentP z))
      (mul_nonneg (centralScale_pos z).le hR)]
    apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
    intro x hx
    have hx1 : x ∈ closure PlanarPDE.unitDisk.region := by
      rw [PlanarPDE.unitDisk_closure]
      exact Metric.ball_subset_closedBall ((Metric.ball_subset_ball hεR) hx)
    exact congrArg (fun t : ℝ => t^(exponentP z)) (heq x hx1).2
  rw [hm,(actual_plane_source_masses z S).1,actual_local_first_flux z hR hεR,
    (actual_central_fluxes z).1]
  have hc : exponentQ z/centerM z ≠ 0 := (div_pos (zero_lt_one.trans z.2.2) (centers_pos z).1).ne'
  rw [show exponentQ z*physicalMassA z/centerM z=(exponentQ z/centerM z)*physicalMassA z by ring,
    mul_div_mul_left _ _ hc,mul_div_mul_left _ _ (mul_pos (by norm_num) Real.pi_pos).ne']

theorem actual_physical_other_source_escape (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    (S : ∀n,PlanarPDE.Solution PlanarPDE.unitDisk (exponentP (z n)) (exponentQ (z n)))
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n => (∫x in Metric.ball (0:E) (centralScale (z n)*R),(S n).v x^(exponentP (z n)))/
      (∫x in PlanarPDE.unitDisk.region,(S n).v x^(exponentP (z n)))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => centralScale (z n)*R) atTop (𝓝 (0:ℝ)) := by
    simpa only [zero_mul] using (actual_central_scale_tendsto_zero z hp hq hr).mul_const R
  apply (actual_radial_source_escape z hp hq hr hR.le).congr'
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn
  exact (physical_first_mass_ratio (z n) (S n) hR.le hn.le).symm

end DiskEndpointInner
