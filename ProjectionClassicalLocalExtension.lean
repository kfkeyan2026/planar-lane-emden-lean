import ProjectionClassicalGlobalGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Actual finite-Cn extension of a germ on an open domain, by a concrete bump.
Only local equality is asserted, retaining all genuine derivatives at x. -/
theorem local_contDiff_extension {Ω : Set V} (hΩ : IsOpen Ω)
    {v : V → ℝ} {n : ℕ∞} (hv : ContDiffOn ℝ n v Ω) {x : V} (hx : x ∈ Ω) :
    ∃ r > 0, ball x r ⊆ Ω ∧ ∃ g : V → ℝ, ContDiff ℝ n g ∧ EqOn g v (ball x r) := by
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  let β : ContDiffBump x := ⟨R/4,R/2,by positivity,by linarith⟩
  have hs : tsupport β ⊆ Ω := by
    rw [β.tsupport_eq]
    exact (closedBall_subset_ball (show β.rOut < R by change R/2 < R; linarith)).trans hball
  let g : V → ℝ := fun y => β y*v y
  refine ⟨R/4,by positivity,(ball_subset_ball (by linarith : R/4 ≤ R)).trans hball,g,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport β
    · exact β.contDiffAt.mul ((hv y (hs hy)).contDiffAt (hΩ.mem_nhds (hs hy)))
    · apply (contDiffAt_const : ContDiffAt ℝ n (fun _ : V => (0 : ℝ)) y).congr_of_eventuallyEq
      filter_upwards [(isClosed_closure : IsClosed (tsupport (β : V → ℝ))).isOpen_compl.mem_nhds hy] with z hz
      change β z*v z = 0
      rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
  · intro y hy
    change β y*v y=v y
    rw [β.one_of_mem_closedBall (ball_subset_closedBall hy),one_mul]

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
