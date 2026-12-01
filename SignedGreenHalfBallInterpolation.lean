import SignedGreenDirectionalInterpolation
import ProjectionCoordinateOperatorBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Metric
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- At every point of the smaller closed half-ball, both positive coordinate
segments remain in the larger closed half-ball. Thus the actual gradient has
a boundary-valid one-sided interpolation bound, including the flat boundary. -/
theorem halfBall_holder_interpolation {c : E} {R t A H β : ℝ}
    (hc : 0 ≤ c 1) (hR : 0 < R) (ht : 0 < t) (htR : 4*t ≤ R)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hβ : 0 ≤ β)
    {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f (closedBall c R ∩ {x : E | 0 ≤ x 1}))
    (hval : ∀ x ∈ closedBall c R ∩ {x : E | 0 ≤ x 1}, |f x| ≤ A)
    (hholder : ∀ x ∈ closedBall c R ∩ {x : E | 0 ≤ x 1},
      ∀ y ∈ closedBall c R ∩ {x : E | 0 ≤ x 1},
      ‖iteratedFDerivWithin ℝ 2 f (closedBall c R ∩ {x : E | 0 ≤ x 1}) x-
        iteratedFDerivWithin ℝ 2 f (closedBall c R ∩ {x : E | 0 ≤ x 1}) y‖ ≤ H*dist x y^β) :
    ∀ x ∈ closedBall c (R/2) ∩ {x : E | 0 ≤ x 1},
      ‖fderivWithin ℝ f (closedBall c R ∩ {x : E | 0 ≤ x 1}) x‖ ≤
        8*A/t+8*H*(2*t)^β*t := by
  obtain ⟨_,_,_,huq⟩ := halfBall_geometry hc hR
  intro x hx
  have hnonneg : 0 ≤ 4*A/t+4*H*(2*t)^β*t := by positivity
  have hdir (i : Fin 2) :
      ‖fderivWithin ℝ f (closedBall c R ∩ {x : E | 0 ≤ x 1}) x
        (EuclideanSpace.single i 1)‖ ≤ 4*A/t+4*H*(2*t)^β*t := by
    have hseg : ∀ s ∈ Icc (0 : ℝ) (2*t),
        x+s • EuclideanSpace.single i 1 ∈ closedBall c R ∩ {x : E | 0 ≤ x 1} := by
      intro s hs
      constructor
      · rw [mem_closedBall]
        have hd := dist_triangle (x+s • EuclideanSpace.single i 1) x c
        have hstep : dist (x+s • EuclideanSpace.single i 1) x = s := by
          simp [dist_eq_norm,norm_smul,abs_of_nonneg hs.1]
        rw [hstep] at hd
        have hxR := mem_closedBall.mp hx.1
        linarith [hs.2]
      · change 0 ≤ x 1+(s • EuclideanSpace.single i (1 : ℝ)) 1
        fin_cases i
        · simpa using hx.2
        · simpa using add_nonneg hx.2 hs.1
    simpa only [Real.norm_eq_abs] using
      directional_holder_interpolation huq hf ht hA hH hβ
        (by simp : ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1) hseg hval hholder
  have hb := plane_linear_norm_le_coordinate_bound _ hnonneg hdir
  exact hb.trans_eq (by ring)

end RadialPower.SignedGreen
