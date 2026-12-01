import ProjectionClassicalRepresentatives
import Mathlib.Geometry.Manifold.Instances.Real

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The actual open half-ball is convex and has the expected closed half-ball
as its closure. The center may be on or above the boundary hyperplane. -/
theorem halfBall_geometry {c : V} {R : ℝ} (hc : 0 ≤ c 1) (hR : 0 < R) :
    IsOpen (ball c R ∩ {x : V | 0 < x 1}) ∧
    Convex ℝ (ball c R ∩ {x : V | 0 < x 1}) ∧
    closure (ball c R ∩ {x : V | 0 < x 1}) =
      closedBall c R ∩ {x : V | 0 ≤ x 1} ∧
    UniqueDiffOn ℝ (closedBall c R ∩ {x : V | 0 ≤ x 1}) := by
  have hlin : IsLinearMap ℝ (fun x : V => x 1) :=
    ⟨by intros; rfl, by intros; rfl⟩
  have hconv : Convex ℝ (closedBall c R ∩ {x : V | 0 ≤ x 1}) :=
    (convex_closedBall c R).inter (convex_halfSpace_ge hlin 0)
  have hint : interior (closedBall c R ∩ {x : V | 0 ≤ x 1}) =
      ball c R ∩ {x : V | 0 < x 1} := by
    rw [interior_inter, interior_closedBall c hR.ne', interior_halfSpace]
  have hn : (interior (closedBall c R ∩ {x : V | 0 ≤ x 1})).Nonempty := by
    rw [hint]
    refine ⟨c + EuclideanSpace.single 1 (R/2), ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single]
      rw [Real.norm_eq_abs, abs_of_pos (half_pos hR)]
      linarith
    · change 0 < c 1 + R/2
      linarith
  have hclosed : IsClosed (closedBall c R ∩ {x : V | 0 ≤ x 1}) :=
    isClosed_closedBall.inter (isClosed_le continuous_const (by fun_prop))
  refine ⟨isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop)),
    (convex_ball c R).inter (convex_halfSpace_gt hlin 0), ?_,
    uniqueDiffOn_convex hconv hn⟩
  rw [← hint, hconv.closure_interior_eq_closure_of_nonempty_interior hn, hclosed.closure_eq]

/-- The same Sobolev representatives give genuine C2 on the literal closed
half-ball, with true boundary first derivatives and true derivatives of every
gradient component. -/
theorem contDiffOn_two_closedHalfBall_of_sobolev_representatives
    {p q : ℝ≥0∞} {f u : V → ℝ} {G : V → V} {H : Fin 2 → V → V}
    {c : V} {R : ℝ} (hc : 0 ≤ c 1) (hR : 0 < R)
    (w : DeGiorgi.MemW1pWitness p f (ball c R ∩ {x : V | 0 < x 1}))
    (wG : ∀ i, DeGiorgi.MemW1pWitness q (fun x => w.weakGrad x i)
      (ball c R ∩ {x : V | 0 < x 1}))
    (hu : Continuous u) (hG : Continuous G) (hH : ∀ i, Continuous (H i))
    (huf : f =ᵐ[volume.restrict (ball c R ∩ {x : V | 0 < x 1})] u)
    (hGw : w.weakGrad =ᵐ[volume.restrict (ball c R ∩ {x : V | 0 < x 1})] G)
    (hHw : ∀ i, (wG i).weakGrad =ᵐ[volume.restrict (ball c R ∩ {x : V | 0 < x 1})] H i) :
    ContDiffOn ℝ 2 u (closedBall c R ∩ {x : V | 0 ≤ x 1}) ∧
    (∀ x, HasFDerivWithinAt u (innerSL ℝ (G x))
      (closedBall c R ∩ {x : V | 0 ≤ x 1}) x) ∧
    (∀ i x, HasFDerivWithinAt (fun y => G y i) (innerSL ℝ (H i x))
      (closedBall c R ∩ {x : V | 0 ≤ x 1}) x) := by
  obtain ⟨ho,hc',he,_⟩ := halfBall_geometry hc hR
  simpa only [he] using
    contDiffOn_two_closure_of_sobolev_representatives ho hc' w wG hu hG hH huf hGw hHw

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
