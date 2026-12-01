import ProjectionTripleOriginalSource
import ProjectionFiniteBoundaryPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryGeometry
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Three actual smooth cutoffs with fixed nested support and plateau radii. -/
theorem fixed_three_cutoff_geometry (z : EuclideanPlane) {r : ℝ} (hr : 0 < r) :
    ∃ (η : Fin 3 → EuclideanPlane → ℝ) (D : Fin 3 → Set EuclideanPlane),
      (∀ i,ContDiff ℝ (⊤ : ℕ∞) (η i)) ∧ (∀ i,HasCompactSupport (η i)) ∧
      (∀ i,IsOpen (D i)) ∧ (∀ i,D i ⊆ Metric.ball z r ∩ HalfPlane) ∧
      (∀ i,tsupport (η i) ⊆ Metric.ball z r) ∧
      (∀ i,tsupport (η i) ∩ HalfPlane ⊆ D i) ∧
      EqOn (η 0) (fun _ => 1) (D 1) ∧ EqOn (η 1) (fun _ => 1) (D 2) ∧
      EqOn (η 2) (fun _ => 1) (Metric.ball z (r/64)) := by
  let a : Fin 3 → ℝ := ![r,r/4,r/16]
  have ha (i : Fin 3) : 0 < a i := by fin_cases i <;> dsimp [a] <;> positivity
  have har (i : Fin 3) : a i ≤ r := by fin_cases i <;> dsimp [a] <;> linarith
  let β (i : Fin 3) : ContDiffBump z :=
    ⟨a i/4,a i/2,div_pos (ha i) (by norm_num),by linarith [ha i]⟩
  let D (i : Fin 3) := Metric.ball z (a i) ∩ HalfPlane
  have hT : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  have hs (i : Fin 3) : tsupport (β i) ⊆ Metric.ball z (a i) := by
    rw [(β i).tsupport_eq]
    exact Metric.closedBall_subset_ball (show (β i).rOut < a i by dsimp [β]; linarith [ha i])
  refine ⟨fun i => β i,D,fun i => (β i).contDiff,fun i => (β i).hasCompactSupport,
    fun i => Metric.isOpen_ball.inter hT,?_,?_,?_,?_,?_,?_⟩
  · intro i x hx
    exact ⟨Metric.ball_subset_ball (har i) hx.1,hx.2⟩
  · intro i
    exact (hs i).trans (Metric.ball_subset_ball (har i))
  · intro i x hx
    exact ⟨hs i hx.1,hx.2⟩
  · intro x hx
    apply (β 0).one_of_mem_closedBall
    exact Metric.ball_subset_closedBall hx.1
  · intro x hx
    apply (β 1).one_of_mem_closedBall
    have he : (β 1).rIn = a 2 := by dsimp [β,a]; ring
    rw [he]
    exact Metric.ball_subset_closedBall hx.1
  · intro x hx
    apply (β 2).one_of_mem_closedBall
    have he : (β 2).rIn = r/64 := by dsimp [β,a]; ring
    rw [he]
    exact Metric.ball_subset_closedBall hx

end RadialPower.ProjectionBoundaryGeometry
