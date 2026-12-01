import SharpDiskGeometry
import MatchingComplete

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace RadialPower.DiskCompactRatio
open ProjectionBoundaryRegularity.ClassicalBridge Matching MatchingGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem disk_regular_part_center_zero
    (hg : ∀ x ∈ frontier (Metric.ball (0:E) 1), C4GraphBoundaryAt (Metric.ball (0:E) 1) x) :
    ∀ x ∈ closure (Metric.ball (0:E) 1),
      greenRegularPart Metric.isOpen_ball Metric.isBounded_ball hg 0
        (Metric.mem_ball_self (by norm_num)) x=0 := by
  have hh := greenRegularPart_spec Metric.isOpen_ball Metric.isBounded_ball hg 0
    (Metric.mem_ball_self (by norm_num))
  apply hh.2.2.2.1 (fun _:E=>0) continuousOn_const (fun _ _=>harmonicAt_const 0)
  intro x hx
  have hn : ‖x‖=1 := by
    simpa only [frontier_ball (0:E) (by norm_num : (1:ℝ)≠0),Metric.mem_sphere,dist_zero_right] using hx
  simp only [sub_zero,hn,div_self (by norm_num : (1:ℝ)≠0),Real.log_one,zero_div]

theorem disk_canonical_robin_center_zero
    (hg : ∀ x ∈ frontier (Metric.ball (0:E) 1), C4GraphBoundaryAt (Metric.ball (0:E) 1) x) :
    canonicalRobin Metric.isOpen_ball Metric.isBounded_ball hg 0=0 := by
  rw [canonical_matching_robin_eq Metric.isOpen_ball Metric.isBounded_ball hg
    (Metric.mem_ball_self (by norm_num))]
  exact disk_regular_part_center_zero hg 0 (subset_closure (Metric.mem_ball_self (by norm_num)))

end RadialPower.DiskCompactRatio
