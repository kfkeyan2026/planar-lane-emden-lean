import SharpSupportedHolder
import LinearDirichletData

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open scoped BoundedContinuousFunction NNReal

namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis.Schauder

/-- The usual Holder norm controls the supremum norm of the same function. -/
def holderToBoundedContinuous {X : Type*} [MetricSpace X]
    {α : ℝ≥0} (hα : 0 < α) :
    BoundedHolderSpace (X := X) (F := ℝ) α →L[ℝ] (X →ᵇ ℝ) :=
  (show BoundedHolderSpace (X := X) (F := ℝ) α →ₗ[ℝ] (X →ᵇ ℝ) from
    { toFun f := BoundedContinuousFunction.mkOfBound
        ⟨fun x => f x, (boundedHolderSpace_holderWith f).continuous hα⟩ (2 * ‖f‖)
        (by
          intro x y
          exact (dist_le_norm_add_norm (f x) (f y)).trans (by
            linarith [norm_boundedHolderSpace_apply_le f x, norm_boundedHolderSpace_apply_le f y]))
      map_add' f g := by ext x; rfl
      map_smul' c f := by ext x; rfl }).mkContinuous 1 (by
        intro f
        rw [one_mul]
        apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
        intro x
        exact norm_boundedHolderSpace_apply_le f x)

@[simp] theorem holderToBoundedContinuous_apply {X : Type*} [MetricSpace X]
    {α : ℝ≥0} (hα : 0 < α) (f : BoundedHolderSpace (X := X) (F := ℝ) α) (x : X) :
    holderToBoundedContinuous hα f x = f x := rfl

theorem holderToBoundedContinuous_norm_le {X : Type*} [MetricSpace X]
    {α : ℝ≥0} (hα : 0 < α) (f : BoundedHolderSpace (X := X) (F := ℝ) α) :
    ‖holderToBoundedContinuous hα f‖ ≤ ‖f‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
  exact norm_boundedHolderSpace_apply_le f

end RadialPower.SharpSchauder
