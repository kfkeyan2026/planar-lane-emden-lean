import DifferentialGeometry.External.DeGiorgi.WeakFormulation.SmoothTests
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Dual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryGeometry.Rigid
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Arbitrary orthogonal coordinates followed by an arbitrary translation. -/
def chart (e : V ≃ₗᵢ[ℝ] V) (a : V) : V ≃ₜ V :=
  e.toHomeomorph.trans (Homeomorph.addRight a)

@[simp] theorem chart_apply (e : V ≃ₗᵢ[ℝ] V) (a x : V) : chart e a x = e x+a := rfl

@[simp] theorem chart_symm_apply (e : V ≃ₗᵢ[ℝ] V) (a x : V) :
    (chart e a).symm x = e.symm (x-a) := rfl

theorem chart_contDiff (e : V ≃ₗᵢ[ℝ] V) (a : V) {n : ℕ∞ω} : ContDiff ℝ n (chart e a) :=
  e.contDiff.add contDiff_const

theorem chart_symm_contDiff (e : V ≃ₗᵢ[ℝ] V) (a : V) {n : ℕ∞ω} :
    ContDiff ℝ n (chart e a).symm :=
  e.symm.contDiff.comp (contDiff_id.sub contDiff_const)

theorem chart_hasFDerivAt (e : V ≃ₗᵢ[ℝ] V) (a x : V) :
    HasFDerivAt (chart e a) e.toContinuousLinearEquiv.toContinuousLinearMap x := by
  exact e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.add_const a

theorem chart_measurePreserving (e : V ≃ₗᵢ[ℝ] V) (a : V) :
    MeasurePreserving (chart e a) volume volume :=
  (measurePreserving_add_right (volume : Measure V) a).comp e.measurePreserving

theorem chart_restrict_measurePreserving (e : V ≃ₗᵢ[ℝ] V) (a : V) (Ω : Set V) :
    MeasurePreserving (chart e a) (volume.restrict ((chart e a) ⁻¹' Ω)) (volume.restrict Ω) :=
  (chart_measurePreserving e a).restrict_preimage_emb (chart e a).measurableEmbedding Ω

theorem smoothGradField_innerSL (u : V → ℝ) (x : V) :
    innerSL ℝ (DeGiorgi.smoothGradField u x) = fderiv ℝ u x := by
  apply ContinuousLinearMap.ext
  intro v
  rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simp [EuclideanSpace.basisFun_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, DeGiorgi.smoothGradField]

/-- The actual classical gradient transforms by the inverse orthogonal map.
This is the exact same-gradient identity used by the Sobolev transport. -/
theorem smoothGradField_comp_chart (e : V ≃ₗᵢ[ℝ] V) (a : V)
    {u : V → ℝ} {x : V} (hu : DifferentiableAt ℝ u (chart e a x)) :
    DeGiorgi.smoothGradField (u ∘ chart e a) x =
      e.symm (DeGiorgi.smoothGradField u (chart e a x)) := by
  apply (innerSL_inj (𝕜 := ℝ)).mp
  rw [smoothGradField_innerSL]
  rw [(hu.hasFDerivAt.comp x (chart_hasFDerivAt e a x)).fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change fderiv ℝ u (chart e a x) (e v) = _
  rw [← smoothGradField_innerSL]
  change ⟪DeGiorgi.smoothGradField u (chart e a x),e v⟫_ℝ =
    ⟪e.symm (DeGiorgi.smoothGradField u (chart e a x)),v⟫_ℝ
  exact (e.symm.inner_map_eq_flip _ _).symm

end RadialPower.ProjectionBoundaryGeometry.Rigid
