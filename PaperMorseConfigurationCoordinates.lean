import PaperMorseCoreGramCoordinates
import TransportCoordinateIdentification
import PaperMorseNativeHessianCount

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped BigOperators InnerProductSpace
namespace PlanarArxiv.GroundStateEnergy
open RadialPower.Matching
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N:ℕ}

def configurationCoordinates : (Fin N→E)≃ₗ[ℝ](Fin N×Fin 2→ℝ) where
  toFun:=coreCoordinates
  invFun:=fun x i=>WithLp.toLp 2 (fun k=>x (i,k))
  left_inv:=fun _=>rfl
  right_inv:=fun _=>rfl
  map_add':=fun _ _=>rfl
  map_smul':=fun _ _=>rfl

theorem configurationCoordinates_direction (i:Fin N×Fin 2):
    configurationCoordinates.symm (Pi.single i (1:ℝ))=configurationCoordinateDirection i.1 i.2:=by
  rcases i with ⟨i,k⟩
  funext j
  ext l
  change (Pi.single (i,k) (1:ℝ) : Fin N×Fin 2→ℝ) (j,l)=(configurationCoordinateDirection i k j) l
  by_cases hj:i=j
  · subst j
    by_cases hl:k=l
    · subst l;simp [configurationCoordinateDirection]
    · simp [configurationCoordinateDirection,Ne.symm hl]
  · simp [configurationCoordinateDirection,Ne.symm hj]

def coordinateHessian (L:(Fin N→E)→L[ℝ](Fin N→E)) :
    (Fin N×Fin 2→ℝ)→ₗ[ℝ](Fin N×Fin 2→ℝ):=
  configurationCoordinates.toLinearMap.comp (L.toLinearMap.comp configurationCoordinates.symm.toLinearMap)

theorem coordinateHessian_apply (L:(Fin N→E)→L[ℝ](Fin N→E)) (i j:Fin N×Fin 2):
    coordinateHessian L (Pi.single i 1) j=L (configurationCoordinateDirection i.1 i.2) j.1 j.2:=by
  change coreCoordinates (L (configurationCoordinates.symm (Pi.single i 1))) j=_
  rw [configurationCoordinates_direction]
  rfl

theorem coordinateHessian_surjective (L:(Fin N→E)≃L[ℝ](Fin N→E)):
    Function.Surjective (coordinateHessian L.toContinuousLinearMap):=
  configurationCoordinates.surjective.comp (L.surjective.comp configurationCoordinates.symm.surjective)

theorem corePair_configuration (x y:Fin N→E):
    MorseDirections.corePair (coreCoordinates x) (coreCoordinates y)=∑i,inner ℝ (x i) (y i):=by
  simp only [MorseDirections.corePair,coreCoordinates,Fintype.sum_prod_type,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,mul_comm]

end PlanarArxiv.GroundStateEnergy
