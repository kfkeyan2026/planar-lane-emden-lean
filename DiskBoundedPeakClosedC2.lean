import DiskBoundedPeakSelectedC2

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting DiskRadialFamily
open scoped Topology
namespace PlanarPDE.DiskAllPath

theorem disk_closure_uniqueDiff : UniqueDiffOn ℝ (closure unitDisk.region) := by
  rw [unitDisk_closure]
  apply uniqueDiffOn_convex (convex_closedBall (0:Plane) 1)
  rw [interior_closedBall (0:Plane) (by norm_num : (1:ℝ) ≠ 0)]
  exact ⟨0,Metric.mem_ball_self (by norm_num)⟩

/-- Equality on the actual closed disk transfers both genuine within jets;
it places no condition on the comparison function outside the disk. -/
theorem closed_disk_C2_jets_eq {f F : Plane → ℝ} (hF : ContDiff ℝ 2 F)
    (hEq : EqOn f F (closure unitDisk.region)) :
    ContDiffOn ℝ 2 f (closure unitDisk.region) ∧
    ∀x∈closure unitDisk.region,
      fderivWithin ℝ f (closure unitDisk.region) x = fderiv ℝ F x ∧
      fderivWithin ℝ (fderivWithin ℝ f (closure unitDisk.region))
        (closure unitDisk.region) x = fderiv ℝ (fderiv ℝ F) x := by
  have hD : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hDD : Differentiable ℝ (fderiv ℝ F) :=
    ((contDiff_succ_iff_fderiv (n:=1)).mp hF).2.2.differentiable (by norm_num)
  have hj : EqOn (fderivWithin ℝ f (closure unitDisk.region)) (fderiv ℝ F)
      (closure unitDisk.region) := by
    intro x hx
    rw [fderivWithin_congr' hEq hx,(hD x).fderivWithin (disk_closure_uniqueDiff x hx)]
  refine ⟨hF.contDiffOn.congr hEq,fun x hx => ⟨hj hx,?_⟩⟩
  rw [fderivWithin_congr' hj hx,(hDD x).fderivWithin (disk_closure_uniqueDiff x hx)]

def diskClosedC2Size (f g : Plane → ℝ) (x : Plane) : ℝ :=
  |f x| + |g x| +
  ‖fderivWithin ℝ f (closure unitDisk.region) x‖ +
  ‖fderivWithin ℝ g (closure unitDisk.region) x‖ +
  ‖fderivWithin ℝ (fderivWithin ℝ f (closure unitDisk.region)) (closure unitDisk.region) x‖ +
  ‖fderivWithin ℝ (fderivWithin ℝ g (closure unitDisk.region)) (closure unitDisk.region) x‖

/-- A single closed-annulus constant controls the literal original solution
and both of its planar within derivatives, for every unordered exponent pair. -/
theorem actual_disk_closed_exterior_C2 {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : ℝ, 2 ≤ p → 2 ≤ q →
      ∀ S : Solution unitDisk p q,
        ContDiffOn ℝ 2 S.u (closure unitDisk.region) ∧
        ContDiffOn ℝ 2 S.v (closure unitDisk.region) ∧
        ∀x : Plane, ρ ≤ ‖x‖ → ‖x‖ ≤ 1 → diskClosedC2Size S.u S.v x ≤ C/min p q := by
  obtain ⟨C,hC,hbound⟩ := selected_exterior_C2_budget hρ hρ1
  refine ⟨C,hC,?_⟩
  intro p q hp hq S
  have hp1 : 1 < p := by linarith
  have hq1 : 1 < q := by linarith
  let z : Exponents := ⟨(p,q),hp1,hq1⟩
  have hEq := DiskAllPositive.actual_solution_eq_selected hp1 hq1 S
  have hu : EqOn S.u (selectedPlaneU z) (closure unitDisk.region) := fun x hx => (hEq x hx).1
  have hv : EqOn S.v (selectedPlaneV z) (closure unitDisk.region) := fun x hx => (hEq x hx).2
  have hju := closed_disk_C2_jets_eq (selected_plane_C2 z).1 hu
  have hjv := closed_disk_C2_jets_eq (selected_plane_C2 z).2 hv
  refine ⟨hju.1,hjv.1,?_⟩
  intro x hx hx1
  have hxc : x ∈ closure unitDisk.region := by
    simpa only [unitDisk_closure,Metric.mem_closedBall,dist_zero_right] using hx1
  unfold diskClosedC2Size
  rw [hu hxc,hv hxc,(hju.2 x hxc).1,(hjv.2 x hxc).1,
    (hju.2 x hxc).2,(hjv.2 x hxc).2]
  exact hbound p q hp hq x hx hx1

end PlanarPDE.DiskAllPath
