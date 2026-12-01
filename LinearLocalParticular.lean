import LinearNewtonPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
open SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A C1 right-hand side on the actual open domain admits a genuine local
C2 particular Poisson solution, constructed from a compact extension and the
literal Newton integral. No regularity of an unknown solution is assumed. -/
theorem local_C1_poisson_particular {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℝ} (hf : ContDiffOn ℝ 1 f Ω) {x : E} (hx : x∈Ω) :
    ∃ r>0, ball x r⊆Ω ∧ ∃ N : E → ℝ, ContDiff ℝ 2 N ∧
      EqOn (fun y => -Laplacian.laplacian N y) f (ball x r) := by
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  let β : ContDiffBump x := ⟨R/4,R/2,by positivity,by linarith⟩
  have hs : tsupport β⊆Ω := by
    rw [β.tsupport_eq]
    exact (closedBall_subset_ball (show β.rOut<R by change R/2<R; linarith)).trans hball
  let g : E → ℝ := fun y => β y*f y
  have hg : ContDiff ℝ 1 g := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y∈tsupport β
    · exact β.contDiffAt.mul ((hf y (hs hy)).contDiffAt (hΩ.mem_nhds (hs hy)))
    · apply (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : E => (0:ℝ)) y).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (β : E → ℝ)).isOpen_compl.mem_nhds hy] with z hz
      change β z*f z=0
      rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
  have hcg : HasCompactSupport g := β.hasCompactSupport.mul_right
  refine ⟨R/4,by positivity,(ball_subset_ball (by linarith : R/4≤R)).trans hball,
    newtonPotential g,compact_C1_newtonPotential_contDiff hg hcg,?_⟩
  intro y hy
  dsimp only
  rw [compact_C1_newtonPotential_poisson hg hcg]
  change β y*f y=f y
  rw [β.one_of_mem_closedBall (ball_subset_closedBall hy),one_mul]

end RadialPower.ProjectedLinear
