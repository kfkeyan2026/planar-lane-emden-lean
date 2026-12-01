import ProjectionClassicalHalfBallBounds
import Mathlib.MeasureTheory.Measure.OpenPos

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Equality of genuine representatives on the closed domain transfers the
actual within derivatives, including the Hessian Holder estimate. -/
theorem classicalHalfBallC2Bound_congr {q r N : ℝ} {c : E} {v f : E → ℝ}
    (h : ClassicalHalfBallC2Bound q c r v N)
    (he : EqOn v f (Metric.closedBall c r ∩ {x : E | 0≤x 1})) :
    ClassicalHalfBallC2Bound q c r f N := by
  obtain ⟨hreg,hv,hg,hh,hvh,hgh,hhh⟩ := h
  have hd x (hx : x∈Metric.closedBall c r ∩ {x : E | 0≤x 1}) :
      fderivWithin ℝ v (Metric.closedBall c r ∩ {x : E | 0≤x 1}) x =
      fderivWithin ℝ f (Metric.closedBall c r ∩ {x : E | 0≤x 1}) x :=
    fderivWithin_congr he (he hx)
  have hdd x (hx : x∈Metric.closedBall c r ∩ {x : E | 0≤x 1}) :=
    iteratedFDerivWithin_congr (𝕜 := ℝ) he hx 2
  refine ⟨hreg.congr he.symm,?_,?_,?_,?_,?_,?_⟩
  · intro x hx; rw [←he hx]; exact hv x hx
  · intro i x hx; rw [←hd x hx]; exact hg i x hx
  · intro i j x hx; rw [←hdd x hx]; exact hh i j x hx
  · intro x hx y hy; rw [←he hx,←he hy]; exact hvh x hx y hy
  · intro i x hx y hy; rw [←hd x hx,←hd y hy]; exact hgh i x hx y hy
  · intro i j x hx y hy; rw [←hdd x hx,←hdd y hy]; exact hhh i j x hx y hy

/-- On an actual interior ball, a continuous AE representative is the same
function at every point of the closed ball, not a separately chosen jet. -/
theorem classicalHalfBallC2Bound_of_interior_ae
    {q r N : ℝ} {c : E} {v f : E → ℝ} (hr : 0<r)
    (hball : Metric.closedBall c r ⊆ UpperHalfPlane)
    (hv : Continuous v) (hf : Continuous f)
    (hae : v =ᵐ[volume.restrict (Metric.ball c r ∩ UpperHalfPlane)] f)
    (h : ClassicalHalfBallC2Bound q c r v N) :
    ClassicalHalfBallC2Bound q c r f N := by
  have hsub : Metric.ball c r ⊆ UpperHalfPlane := Metric.ball_subset_closedBall.trans hball
  have he : EqOn v f (Metric.ball c r) := Measure.eqOn_open_of_ae_eq
    (by simpa only [inter_eq_left.mpr hsub] using hae) Metric.isOpen_ball
    hv.continuousOn hf.continuousOn
  have hec : EqOn v f (Metric.closedBall c r) := by
    simpa only [closure_ball c hr.ne'] using he.closure hv hf
  exact classicalHalfBallC2Bound_congr h (hec.mono inter_subset_left)

end RadialPower.Residual.Spatial
