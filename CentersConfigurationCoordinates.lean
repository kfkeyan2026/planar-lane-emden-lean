import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false
noncomputable section
open Set
open scoped BigOperators

namespace RadialPower.CenterSelection

/-- Flattening the actual ordered planar centers into Euclidean coordinates.
The original configuration space retains its own product norm. -/
def configurationCoordinates (N : ℕ) :
    EuclideanSpace ℝ (Fin N × Fin 2) ≃L[ℝ]
      (Fin N → EuclideanSpace ℝ (Fin 2)) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x i => WithLp.toLp 2 (fun j => x (i,j))
    invFun := fun ξ => WithLp.toLp 2 (fun ij => ξ ij.1 ij.2)
    left_inv := by intro x; ext ij; rfl
    right_inv := by intro ξ; funext i; ext j; rfl
    map_add' := by intro x y; funext i; ext j; rfl
    map_smul' := by intro c x; funext i; ext j; rfl }

@[simp]
theorem configurationCoordinates_apply (N : ℕ)
    (x : EuclideanSpace ℝ (Fin N × Fin 2)) (i : Fin N) (j : Fin 2) :
    configurationCoordinates N x i j = x (i,j) := rfl

@[simp]
theorem configurationCoordinates_symm_apply (N : ℕ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) (j : Fin 2) :
    (configurationCoordinates N).symm ξ (i,j) = ξ i j := rfl

theorem configurationCoordinates_error_bound (N : ℕ)
    (f g : Fin N → EuclideanSpace ℝ (Fin 2)) {ε : ℝ}
    (hε : 0 ≤ ε) (hfg : ∀ i, ‖f i - g i‖ ≤ ε) :
    ‖(configurationCoordinates N).symm f - (configurationCoordinates N).symm g‖ ≤
      ‖(configurationCoordinates N).symm.toContinuousLinearMap‖ * ε := by
  rw [← map_sub]
  refine ((configurationCoordinates N).symm.toContinuousLinearMap.le_opNorm (f-g)).trans ?_
  exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hε).mpr hfg) (norm_nonneg _)

theorem configurationCoordinates_component_bound (N : ℕ)
    (x y : EuclideanSpace ℝ (Fin N × Fin 2)) (i : Fin N) :
    ‖configurationCoordinates N x i - configurationCoordinates N y i‖ ≤
      ‖(configurationCoordinates N).toContinuousLinearMap‖ * ‖x-y‖ := by
  calc
    ‖configurationCoordinates N x i - configurationCoordinates N y i‖ =
        ‖configurationCoordinates N (x-y) i‖ := by rw [map_sub]; rfl
    _ ≤ ‖configurationCoordinates N (x-y)‖ := norm_le_pi_norm _ _
    _ ≤ _ := (configurationCoordinates N).toContinuousLinearMap.le_opNorm _

end RadialPower.CenterSelection
