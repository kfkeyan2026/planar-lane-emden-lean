import NormalizedBoundaryReflection
import DiskDirichletLocalProfile

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Set InnerProductSpace
open scoped Topology
namespace PlanarPDE.NormalizedBoundary

/-- Reflection symmetry in every line through the center gives the literal
same-norm definition of radiality, without choosing a radial replacement. -/
theorem radialOnDisk_of_center_reflections (f : Plane → ℝ)
    (hsym : ∀ e : Plane, ‖e‖ = 1 → ∀ x ∈ Metric.ball (0 : Plane) 1,
      f (planeReflection e 0 x) = f x) : PlanarRadial.RadialOnDisk f := by
  intro x y hx _ hnorm
  by_cases hxy : x = y
  · exact congrArg f hxy
  have hn : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  let e : Plane := ‖x - y‖⁻¹ • (x - y)
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]
  have hspan : (ℝ ∙ e) = ℝ ∙ (x - y) :=
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hn)) _
  have href : planeReflection e 0 x = y := by
    simp only [planeReflection, mul_zero, zero_smul, zero_add, hspan]
    exact Submodule.reflection_sub hnorm
  simpa only [href] using (hsym e he x hx).symm

end PlanarPDE.NormalizedBoundary
