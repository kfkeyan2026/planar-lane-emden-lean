import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
namespace PlanarPDE.LeastEnergy

/-- Uniform approximation of the unit-ball image by bounded portions of a
genuine compact operator gives compactness. The approximation may be nonlinear. -/
theorem isCompactOperator_of_uniform_bounded_approximation
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (T : X →L[ℝ] Z) (S : Y →L[ℝ] Z) (hS : IsCompactOperator S)
    (happrox : ∀ε : ℝ, 0 < ε → ∃M : ℝ, ∀x : X, ‖x‖ ≤ 1 →
      ∃y : Y, ‖y‖ ≤ M ∧ ‖T x-S y‖ ≤ ε) :
    IsCompactOperator T := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    T.toLinearMap (by norm_num : (0:ℝ)<1)).mpr
  apply TotallyBounded.isCompact_of_isClosed ?_ isClosed_closure
  apply TotallyBounded.closure
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨M,hM⟩ := happrox (ε/2) (by positivity)
  have htb := (hS.isCompact_closure_image_closedBall M).totallyBounded
  obtain ⟨t,ht,hcover⟩ := Metric.totallyBounded_iff.mp htb (ε/2) (by positivity)
  refine ⟨t,ht,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hxn : ‖x‖ ≤ 1 := by simpa using hx
  obtain ⟨y,hy,hxy⟩ := hM x hxn
  have hys : S y ∈ closure (S '' closedBall 0 M) :=
    subset_closure ⟨y,by simpa using hy,rfl⟩
  obtain ⟨z,hzt,hyz⟩ := mem_iUnion₂.mp (hcover hys)
  apply mem_iUnion₂.mpr
  refine ⟨z,hzt,?_⟩
  have hyz' : dist (S y) z < ε/2 := hyz
  have hxy' : dist (T x) (S y) ≤ ε/2 := by simpa only [dist_eq_norm] using hxy
  exact lt_of_le_of_lt (dist_triangle (T x) (S y) z) (by linarith)

end PlanarPDE.LeastEnergy
