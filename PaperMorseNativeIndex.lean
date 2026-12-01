import PaperMorseConstructedOriginal
import PaperHessianRotation

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped BigOperators
namespace PlanarArxiv.BranchSeparation
open GroundStateEnergy
local notation "E" => PlanarPDE.Plane

/-- Negative inertia in the original configuration space, evaluated with
the ordinary planar scalar product at each center. -/
theorem configurationMorseIndex_eq_native {N:ℕ} (L:(Fin N→E)→L[ℝ](Fin N→E)):
    configurationMorseIndex L=sSup (PaperRelativeIndex.negativeDimensions
      (fun x:Fin N→E=>∑i,inner ℝ (L x i) (x i))):=by
  let q:=fun x:Fin N×Fin 2→ℝ=>MorseDirections.corePair (coordinateHessian L x) x
  have hq:q 0=0:=by simp [q,MorseDirections.corePair]
  have he:=ProjectedSchur.negativeDimensions_equiv configurationCoordinates q hq
  have hf:q ∘ configurationCoordinates=fun x:Fin N→E=>∑i,inner ℝ (L x i) (x i):=by
    funext x
    change MorseDirections.corePair (coreCoordinates (L x)) (coreCoordinates x)=_
    exact corePair_configuration _ _
  rw [hf] at he
  exact congrArg sSup he.symm

end PlanarArxiv.BranchSeparation
