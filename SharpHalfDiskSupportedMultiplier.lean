import SharpHolderLinearComposition
import SharpHalfDiskFoldClamp
import SharpSupportedHolder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section
open scoped NNReal ENNReal

namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis.Schauder

private theorem halfDiskSupportedMultiplier_bound {α : ℝ≥0}
    (a : FlatHolderData α 1)
    (H : BoundedHolderSpace (X := flatHalfDisk 2) (F := ℝ) α) :
    ‖boundedHolderMultiplication a.1
        (holderPrecomposition halfDiskFoldClamp_lipschitzWith H)‖ ≤
      (3 * ‖a‖ * ((1 + (2 : ℝ≥0) ^ (α : ℝ) : ℝ≥0) : ℝ)) * ‖H‖ := by
  have hp := (holderPrecomposition (F := ℝ) (α := α)
    halfDiskFoldClamp_lipschitzWith).le_opNorm H
  have hb := holderPrecomposition_norm_le (F := ℝ) (α := α)
    halfDiskFoldClamp_lipschitzWith
  calc
    _ ≤ 3 * ‖a.1‖ * ‖holderPrecomposition halfDiskFoldClamp_lipschitzWith H‖ :=
      boundedHolderProduct_norm_le a.1 _
    _ ≤ 3 * ‖a‖ * (((1 + (2 : ℝ≥0) ^ (α : ℝ) : ℝ≥0) : ℝ) * ‖H‖) :=
      mul_le_mul_of_nonneg_left
        (hp.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg H))) (by positivity)
    _ = _ := by ring

/-- Extend a half-disk Holder datum by the actual fold-clamp map, then
multiply by a coefficient supported in the unit disk. -/
def halfDiskSupportedMultiplier {α : ℝ≥0} (a : FlatHolderData α 1) :
    BoundedHolderSpace (X := flatHalfDisk 2) (F := ℝ) α →L[ℝ]
      FlatHolderData α 1 :=
  (show BoundedHolderSpace (X := flatHalfDisk 2) (F := ℝ) α →ₗ[ℝ]
      FlatHolderData α 1 from
    { toFun H := ⟨boundedHolderMultiplication a.1
        (holderPrecomposition halfDiskFoldClamp_lipschitzWith H), by
          intro z hz
          change a.1 z * H (halfDiskFoldClamp z) = 0
          rw [a.2 z hz, zero_mul]⟩
      map_add' H J := by
        apply Subtype.ext
        apply boundedHolderSpace_ext
        intro z
        change a.1 z * (H (halfDiskFoldClamp z) + J (halfDiskFoldClamp z)) =
          a.1 z * H (halfDiskFoldClamp z) + a.1 z * J (halfDiskFoldClamp z)
        ring
      map_smul' c H := by
        apply Subtype.ext
        apply boundedHolderSpace_ext
        intro z
        change a.1 z * (c * H (halfDiskFoldClamp z)) =
          c * (a.1 z * H (halfDiskFoldClamp z))
        ring }).mkContinuous
    (3 * ‖a‖ * ((1 + (2 : ℝ≥0) ^ (α : ℝ) : ℝ≥0) : ℝ))
    (halfDiskSupportedMultiplier_bound a)

@[simp]
theorem halfDiskSupportedMultiplier_apply {α : ℝ≥0} (a : FlatHolderData α 1)
    (H : BoundedHolderSpace (X := flatHalfDisk 2) (F := ℝ) α) (z : ℂ) :
    (halfDiskSupportedMultiplier a H).1 z = a.1 z * H (halfDiskFoldClamp z) := rfl

theorem halfDiskSupportedMultiplier_norm_le {α : ℝ≥0} (a : FlatHolderData α 1) :
    ‖halfDiskSupportedMultiplier a‖ ≤
      3 * ‖a‖ * ((1 + (2 : ℝ≥0) ^ (α : ℝ) : ℝ≥0) : ℝ) := by
  apply (halfDiskSupportedMultiplier a).opNorm_le_bound (by positivity)
  exact halfDiskSupportedMultiplier_bound a

theorem halfDiskSupportedMultiplier_apply_upper_unit {α : ℝ≥0}
    (a : FlatHolderData α 1)
    (H : BoundedHolderSpace (X := flatHalfDisk 2) (F := ℝ) α)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (him : 0 ≤ z.im) :
    (halfDiskSupportedMultiplier a H).1 z =
      a.1 z * H ⟨z, hz.trans (by norm_num), him⟩ := by
  rw [halfDiskSupportedMultiplier_apply]
  congr 2
  exact Subtype.ext (halfDiskFoldClamp_coe_of_norm_le_one z hz him)

end RadialPower.SharpSchauder
