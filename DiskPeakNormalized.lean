import DiskMomentGrowth
import DiskGreenUpper

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace PlanarPDE

theorem disk_peak_normalized_uniform_u {p q : ℕ → ℝ}
    (s : ∀ n, Solution unitDisk (p n) (q n))
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 ≤ q n) (hpTop : Tendsto p atTop atTop)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v)
    {e : Plane} (he : ‖e‖=1) {ε : ℝ} (hε : 0 < ε) (_hε1 : ε < 1) :
    TendstoUniformlyOn (fun n r => rayProfile (s n).u e r/(s n).u 0)
      (fun _ => 0) atTop (Icc ε 1) := by
  have hratio : Tendsto (fun n => radialMass (fun t => (rayProfile (s n).v e t)^(p n)) 1/(s n).u 0)
      atTop (𝓝 0) := by
    have h := (disk_center_over_mass_tendsto_atTop_u s hpTop hq hru hrv he).inv_tendsto_atTop
    change Tendsto (fun n => ((s n).u 0/radialMass (fun t => (rayProfile (s n).v e t)^(p n)) 1)⁻¹)
      atTop (𝓝 0) at h
    simpa only [inv_div] using h
  have hbound : Tendsto (fun n => Real.log (1/ε)*
      (radialMass (fun t => (rayProfile (s n).v e t)^(p n)) 1/(s n).u 0)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hratio.const_mul (Real.log (1/ε))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  filter_upwards [hbound.eventually_lt_const hδ] with n hn
  intro r hr
  have hr0 := hε.trans_le hr.1
  have hM : 0 < (s n).u 0 := (s n).positive_u 0 (by simp [unitDisk])
  have hA := (s n).exchange.disk_radial_power_mass_positive_u (hp n) he
  simp only [Solution.exchange] at hA
  have hW := (s n).disk_profile_nonnegative_u he ⟨hr0.le,hr.2⟩
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (div_nonneg hW hM.le)]
  apply lt_of_le_of_lt _ hn
  calc
    _ ≤ (radialMass (fun t => (rayProfile (s n).v e t)^(p n)) 1*Real.log (1/r))/(s n).u 0 :=
      div_le_div_of_nonneg_right ((s n).disk_green_log_upper_u (hp n) (hru n) (hrv n) he ⟨hr0,hr.2⟩) hM.le
    _ ≤ (radialMass (fun t => (rayProfile (s n).v e t)^(p n)) 1*Real.log (1/ε))/(s n).u 0 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (one_div_le_one_div_of_le hε hr.1)) hA.le) hM.le
    _ = _ := by ring

lemma Solution.disk_radial_closed_u {p q : ℝ} (s : Solution unitDisk p q)
    (hru : RadialOnDisk s.u) {e : Plane} (he : ‖e‖=1)
    {x : Plane} (hx : x ∈ Metric.closedBall (0:Plane) 1) :
    s.u x = rayProfile s.u e ‖x‖ := by
  have hn : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
  by_cases hxi : ‖x‖ < 1
  · exact radial_eq_rayProfile hru he (by simpa only [Metric.mem_ball,dist_zero_right] using hxi)
  · have heq : ‖x‖=1 := le_antisymm hn (le_of_not_gt hxi)
    rw [heq,s.boundary_u x (by simpa only [unitDisk_frontier,Metric.mem_sphere,dist_zero_right] using heq),
      rayProfile_boundary he (by simpa only [unitDisk_frontier] using s.boundary_u)]

theorem disk_peak_normalized_annulus_u {p q : ℕ → ℝ}
    (s : ∀ n, Solution unitDisk (p n) (q n))
    (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 ≤ q n) (hpTop : Tendsto p atTop atTop)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    TendstoUniformlyOn (fun n x => (s n).u x/(s n).u 0) (fun _ => 0) atTop
      (Metric.closedBall (0:Plane) 1 \ Metric.ball 0 ε) := by
  let e : Plane := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he : ‖e‖=1 := by simp [e]
  have h := disk_peak_normalized_uniform_u s hp hq hpTop hru hrv he hε hε1
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ hδ] with n hn
  intro x hx
  have hxn : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx.1
  have hεx : ε ≤ ‖x‖ := by simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hx.2
  change dist 0 ((s n).u x/(s n).u 0) < δ
  rw [(s n).disk_radial_closed_u (hru n) he hx.1]
  exact hn ‖x‖ ⟨hεx,hxn⟩

theorem disk_peak_normalized_annulus_v {p q : ℕ → ℝ}
    (s : ∀ n, Solution unitDisk (p n) (q n))
    (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 < q n) (hqTop : Tendsto q atTop atTop)
    (hru : ∀ n, RadialOnDisk (s n).u) (hrv : ∀ n, RadialOnDisk (s n).v)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    TendstoUniformlyOn (fun n x => (s n).v x/(s n).v 0) (fun _ => 0) atTop
      (Metric.closedBall (0:Plane) 1 \ Metric.ball 0 ε) :=
  disk_peak_normalized_annulus_u (fun n => (s n).exchange) hq hp hqTop hrv hru hε hε1

end PlanarPDE

#print axioms PlanarPDE.disk_peak_normalized_uniform_u
#print axioms PlanarPDE.disk_peak_normalized_annulus_u
#print axioms PlanarPDE.disk_peak_normalized_annulus_v
