import CentersConfigurationCoordinates
import TransportCoordinateIdentification

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
namespace RadialPower.ConstructedNondegenerate
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The native finite multiplier space, with its actual product norm, and
the original configuration space. No change of norm is hidden. -/
def nativeConfigurationCoordinates (N:ℕ) :
    (Fin N×Fin 2→ℝ)≃L[ℝ](Fin N→E) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun:=fun t i=>WithLp.toLp 2 (fun k=>t (i,k))
    invFun:=fun ξ ν=>ξ ν.1 ν.2
    left_inv:=by intro t; rfl
    right_inv:=by intro ξ; rfl
    map_add':=by intro t s; rfl
    map_smul':=by intro c t; rfl }

@[simp] theorem nativeConfigurationCoordinates_apply (N:ℕ)
    (t:Fin N×Fin 2→ℝ) (i:Fin N) (k:Fin 2) :
    nativeConfigurationCoordinates N t i k=t (i,k) := rfl

@[simp] theorem nativeConfigurationCoordinates_symm_apply (N:ℕ)
    (ξ:Fin N→E) (ν:Fin N×Fin 2) :
    (nativeConfigurationCoordinates N).symm ξ ν=ξ ν.1 ν.2 := rfl

end RadialPower.ConstructedNondegenerate
