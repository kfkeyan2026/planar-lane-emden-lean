import DiskPolarIntegral
import DiskConcentration

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace PlanarRadial

lemma radialMass_monotoneOn {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hn : ∀ r ∈ Icc 0 1, 0 ≤ f r) : MonotoneOn (radialMass f) (Icc 0 1) := by
  intro a ha b hb hab
  apply intervalIntegral.integral_mono_interval le_rfl ha.1 hab
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg ht.1.le (hn t ⟨ht.1.le,ht.2.trans hb.2⟩)
  · exact (continuousOn_id.mul (hc.mono (fun t ht => ⟨ht.1,ht.2.trans hb.2⟩))).intervalIntegrable_of_Icc hb.1

end PlanarRadial

namespace PlanarPDE

lemma Solution.disk_profile_nonnegative_u {p q : ℝ} (s : Solution unitDisk p q)
    {e : Plane} (he : ‖e‖=1) {r : ℝ} (hr : r ∈ Icc 0 1) :
    0 ≤ rayProfile s.u e r := by
  apply nonneg_on_closure unitDisk s.positive_u s.boundary_u
  rw [unitDisk_closure,Metric.mem_closedBall,dist_zero_right,norm_ray he hr.1]
  exact hr.2

lemma Solution.disk_radial_power_mass_positive_u {p q a : ℝ} (s : Solution unitDisk p q)
    (ha : 0 < a) {e : Plane} (he : ‖e‖=1) :
    0 < radialMass (fun t => (rayProfile s.u e t)^a) 1 := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · have hc : ContinuousOn (fun t => t*(rayProfile s.u e t)^a) (Icc 0 1) :=
      continuousOn_id.mul ((rayProfile_continuousOn he
      (by simpa only [unitDisk_closure] using s.continuous_u)).rpow_const (fun _ _ => Or.inr ha.le))
    exact hc.intervalIntegrable_of_Icc (by norm_num)
  · intro t ht
    exact mul_pos ht.1 (Real.rpow_pos_of_pos (rayProfile_positive he s.positive_u ht) a)
  · norm_num

lemma Solution.disk_radial_power_mass_monotone_u {p q a : ℝ} (s : Solution unitDisk p q)
    (ha : 0 < a) {e : Plane} (he : ‖e‖=1) :
    MonotoneOn (radialMass (fun t => (rayProfile s.u e t)^a)) (Icc 0 1) := by
  apply radialMass_monotoneOn
  · exact (rayProfile_continuousOn he (by simpa only [unitDisk_closure] using s.continuous_u)).rpow_const
      (fun _ _ => Or.inr ha.le)
  · intro t ht
    exact Real.rpow_nonneg (s.disk_profile_nonnegative_u he ht) a

/-- The normalized radial missing mass is exactly the planar normalized tail;
the angular factor is established by the actual polar integration theorem. -/
theorem Solution.disk_radial_mass_defect_u {p q a r : ℝ} (s : Solution unitDisk p q)
    (ha : 0 < a) (hru : RadialOnDisk s.u) {e : Plane} (he : ‖e‖=1)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    1-radialMass (fun t => (rayProfile s.u e t)^a) r /
      radialMass (fun t => (rayProfile s.u e t)^a) 1 =
    (∫ x in Metric.ball (0:Plane) 1 \ Metric.ball 0 r, (s.u x)^a) /
      (∫ x in Metric.ball (0:Plane) 1, (s.u x)^a) := by
  rw [setIntegral_sdiff Metric.isOpen_ball.measurableSet (s.disk_power_integrable_u ha)
      (Metric.ball_subset_ball hr1),
    disk_integral_radial hru he (fun z => z^a) (by norm_num : (0:ℝ)≤1) le_rfl,
    disk_integral_radial hru he (fun z => z^a) hr hr1]
  have hmass := (s.disk_radial_power_mass_positive_u ha he).ne'
  have hpi := Real.pi_pos.ne'
  field_simp

theorem Solution.disk_radial_mass_defect_bounds_u {p q a ε r : ℝ} (s : Solution unitDisk p q)
    (hp : 0 ≤ p) (ha : 0 < a) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖=1) (hε : 0 < ε) (hε1 : ε < 1) (hr : r ∈ Icc ε 1) :
    0 ≤ 1-radialMass (fun t => (rayProfile s.u e t)^a) r /
      radialMass (fun t => (rayProfile s.u e t)^a) 1 ∧
    1-radialMass (fun t => (rayProfile s.u e t)^a) r /
      radialMass (fun t => (rayProfile s.u e t)^a) 1 ≤ 4/ε^2*(diskTailRatio ε)^a := by
  have hm := s.disk_radial_power_mass_positive_u ha he
  have hmono := s.disk_radial_power_mass_monotone_u ha he
  have hratio := hmono ⟨hε.le.trans hr.1,hr.2⟩ ⟨by norm_num,le_rfl⟩ hr.2
  have hsub := hmono ⟨hε.le,hε1.le⟩ ⟨hε.le.trans hr.1,hr.2⟩ hr.1
  constructor
  · exact sub_nonneg.2 ((div_le_one hm).2 hratio)
  · calc
      _ ≤ 1-radialMass (fun t => (rayProfile s.u e t)^a) ε /
          radialMass (fun t => (rayProfile s.u e t)^a) 1 := by
        exact sub_le_sub_left (div_le_div_of_nonneg_right hsub hm.le) 1
      _ = _ := s.disk_radial_mass_defect_u ha hru he hε.le hε1.le
      _ ≤ _ := (s.disk_power_tail_u hp ha hε hε1 hru hrv).2

theorem disk_normalized_radial_mass_uniform_u {p q a : ℕ → ℝ}
    (s : ∀ n, Solution unitDisk (p n) (q n))
    (hp : ∀ n, 0 ≤ p n) (ha : ∀ n, 0 < a n) (haTop : Tendsto a atTop atTop)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v)
    {e : Plane} (he : ‖e‖=1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    TendstoUniformlyOn (fun n r => radialMass (fun t => (rayProfile (s n).u e t)^(a n)) r /
      radialMass (fun t => (rayProfile (s n).u e t)^(a n)) 1)
      (fun _ => 1) atTop (Icc ε 1) := by
  have ht := diskTailRatio_range hε hε1
  have hpow := (tendsto_rpow_atTop_of_base_lt_one (diskTailRatio ε) (by linarith) ht.2).comp haTop
  have hlim : Tendsto (fun n => 4/ε^2*(diskTailRatio ε)^(a n)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using hpow.const_mul (4/ε^2)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  filter_upwards [hlim.eventually_lt_const hδ] with n hn
  intro r hr
  have hb := (s n).disk_radial_mass_defect_bounds_u (hp n) (ha n) (hru n) (hrv n) he hε hε1 hr
  rw [Real.dist_eq,abs_of_nonneg hb.1]
  exact hb.2.trans_lt hn

end PlanarPDE

#print axioms PlanarPDE.Solution.disk_radial_mass_defect_u
#print axioms PlanarPDE.Solution.disk_radial_mass_defect_bounds_u
#print axioms PlanarPDE.disk_normalized_radial_mass_uniform_u
