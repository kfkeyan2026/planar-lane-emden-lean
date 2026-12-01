import ProjectionBoundaryCutoffH01

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryGeometry

/-- A genuine local equality of domains constructs a smooth cutoff equal to
one on a smaller ball and a literal zero-boundary Sobolev function on the target.
The cutoff itself and its support are constructed, not supplied as certificates. -/
theorem local_domain_agreement_boundary_cutoff {Ω T : Set EuclideanPlane}
    (hΩ : IsOpen Ω) (hT : IsOpen T) {c : EuclideanPlane} {R : ℝ} (hR : 0 < R)
    (hlocal : ∀ x ∈ Metric.ball c R, x ∈ Ω ↔ x ∈ T)
    {u : EuclideanPlane → ℝ} (hu : DeGiorgi.MemH01 u Ω) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∃ η : EuclideanPlane → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ Metric.ball c R ∧ EqOn η (fun _ => 1) (Metric.ball c r) ∧
      DeGiorgi.MemH01 (fun x => η x*Ω.indicator u x) T ∧
      EqOn (fun x => η x*Ω.indicator u x) u (Metric.ball c r ∩ Ω) := by
  let β : ContDiffBump c := ⟨R/4,R/2,by positivity,by linarith⟩
  have hβs : tsupport β ⊆ Metric.ball c R := by
    rw [β.tsupport_eq]
    exact Metric.closedBall_subset_ball (show β.rOut < R by change R/2 < R; linarith)
  have hβ1 : EqOn (β : EuclideanPlane → ℝ) (fun _ => 1) (Metric.ball c (R/4)) := by
    intro x hx
    exact β.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have htarget : tsupport β ∩ Ω ⊆ T := by
    intro x hx
    exact (hlocal x (hβs hx.1)).mp hx.2
  refine ⟨R/4,by positivity,by linarith,β,β.contDiff,β.hasCompactSupport,hβs,hβ1,
    compact_smooth_cutoff_zero_extension_memH01 hΩ hT hu β.contDiff β.hasCompactSupport htarget,?_⟩
  intro x hx
  change β x*Ω.indicator u x = u x
  rw [hβ1 hx.1,indicator_of_mem hx.2,one_mul]

#print axioms local_domain_agreement_boundary_cutoff
end RadialPower.ProjectionBoundaryGeometry
