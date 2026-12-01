import ProjectionWeakSecondLocalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace RadialPower.ProjectionBoundaryGeometry

/-- The same cutoff second-derivative bound holds for the actual uncut datum
on the smaller target ball. No second derivative of the uncut datum is assumed. -/
theorem cutoff_weakSeconds_innerBall {S T : Set EuclideanPlane} (hT : IsOpen T)
    {c : EuclideanPlane} {r R : ℝ} (hrR : r ≤ R)
    (hlocal : ∀ x ∈ Metric.ball c R, x ∈ S ↔ x ∈ T)
    {u η : EuclideanPlane → ℝ} (hη1 : EqOn η (fun _ => 1) (Metric.ball c r))
    (wu : DeGiorgi.MemW1pWitness 2 u S)
    (wv : DeGiorgi.MemW1pWitness 2 (fun x => η x*S.indicator u x) T) {B : ℝ≥0∞}
    (hseconds : ∀ i j : Fin 2, ∃ G : EuclideanPlane → ℝ,
      MemLp G 2 (volume.restrict T) ∧
      DeGiorgi.HasWeakPartialDeriv i G (fun x => wv.weakGrad x j) T ∧
      eLpNorm G 2 (volume.restrict T) ≤ B) :
    ∀ i j : Fin 2, ∃ G : EuclideanPlane → ℝ,
      MemLp G 2 (volume.restrict (Metric.ball c r ∩ T)) ∧
      DeGiorgi.HasWeakPartialDeriv i G (fun x => wu.weakGrad x j) (Metric.ball c r ∩ T) ∧
      eLpNorm G 2 (volume.restrict (Metric.ball c r ∩ T)) ≤ B := by
  have hDS : Metric.ball c r ∩ T ⊆ S := by
    intro x hx
    exact (hlocal x (Metric.ball_subset_ball hrR hx.1)).mpr hx.2
  have he : EqOn (fun x => η x*S.indicator u x) u (Metric.ball c r ∩ T) := by
    intro x hx
    change η x*S.indicator u x = u x
    rw [hη1 hx.1,indicator_of_mem (hDS hx),one_mul]
  exact weakSeconds_localize_eqOn_bound (Metric.isOpen_ball.inter hT)
    hDS inter_subset_right wu wv he hseconds

end RadialPower.ProjectionBoundaryGeometry
