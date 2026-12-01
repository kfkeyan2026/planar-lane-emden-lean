import DiskMonotonicity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter PlanarRadial
open scoped Topology

namespace PlanarPDE

noncomputable def unitDisk : Domain where
  region := Metric.ball (0:Plane) 1
  isOpen := Metric.isOpen_ball
  compact := by rw [closure_ball _ (by norm_num : (1:ℝ) ≠ 0)]; exact isCompact_closedBall _ _
  nonempty := ⟨0,by simp⟩

lemma unitDisk_closure : closure unitDisk.region = Metric.closedBall (0:Plane) 1 := by
  exact closure_ball _ (by norm_num)

lemma unitDisk_frontier : frontier unitDisk.region = Metric.sphere (0:Plane) 1 := by
  exact frontier_ball _ (by norm_num)

theorem Solution.disk_profile_antitone_u {p q : ℝ} (s : Solution unitDisk p q)
    (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) : AntitoneOn (rayProfile s.u e) (Icc 0 1) := by
  apply radial_profile_antitone_of_planar_pde he
    (by simpa only [unitDisk_closure] using s.continuous_u) s.smooth_u hru
    (f := fun r => (rayProfile s.v e r)^p)
  · intro r hr
    exact Real.rpow_nonneg (rayProfile_positive he s.positive_v hr).le _
  · intro x hx
    rw [s.equation_u x hx,radial_eq_rayProfile hrv he hx]

theorem Solution.disk_profile_antitone_v {p q : ℝ} (s : Solution unitDisk p q)
    (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) : AntitoneOn (rayProfile s.v e) (Icc 0 1) :=
  s.exchange.disk_profile_antitone_u hrv hru he

theorem Solution.disk_boundary_ratio_u {p q : ℝ} (s : Solution unitDisk p q)
    (hp : 0 ≤ p) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) {r₀ r₁ : ℝ}
    (h₀ : 0 < r₀) (h₁ : r₀ < r₁) (h₂ : r₁ < 1) :
    rayProfile s.u e r₁ / rayProfile s.u e r₀ ≤ (1-r₁^2)/(1-r₀^2) ∧
      (1-r₁^2)/(1-r₀^2) < 1 := by
  apply disk_radial_ratio he
    (by simpa only [unitDisk_closure] using s.continuous_u) s.smooth_u hru
    (by simpa only [unitDisk_frontier] using s.boundary_u) s.positive_u
    (f := fun r => (rayProfile s.v e r)^p) _ _ h₀ h₁ h₂
  · intro r hr R hR hrR
    apply Real.rpow_le_rpow (rayProfile_positive he s.positive_v hR).le
      ((s.disk_profile_antitone_v hru hrv he) ⟨hr.1.le,hr.2.le⟩ ⟨hR.1.le,hR.2.le⟩ hrR) hp
  · intro x hx
    rw [s.equation_u x hx,radial_eq_rayProfile hrv he hx]

theorem Solution.disk_boundary_ratio_v {p q : ℝ} (s : Solution unitDisk p q)
    (hq : 0 ≤ q) (hru : RadialOnDisk s.u) (hrv : RadialOnDisk s.v)
    {e : Plane} (he : ‖e‖ = 1) {r₀ r₁ : ℝ}
    (h₀ : 0 < r₀) (h₁ : r₀ < r₁) (h₂ : r₁ < 1) :
    rayProfile s.v e r₁ / rayProfile s.v e r₀ ≤ (1-r₁^2)/(1-r₀^2) ∧
      (1-r₁^2)/(1-r₀^2) < 1 :=
  s.exchange.disk_boundary_ratio_u hq hrv hru he h₀ h₁ h₂

end PlanarPDE

#print axioms PlanarPDE.Solution.disk_profile_antitone_u
#print axioms PlanarPDE.Solution.disk_boundary_ratio_u
