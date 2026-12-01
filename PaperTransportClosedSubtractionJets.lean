import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarArxiv.Construction.TransportData
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Mixed parameter/space derivatives of a subtraction on a closed set.
Only the first term requires ambient differentiability. -/
theorem subtracted_closed_spatial_jets_hasDerivAt {S : Set Plane} {x : Plane}
    (hUD : UniqueDiffWithinAt ℝ S x) (F H : ℝ → Plane → ℝ) (D E : Plane → ℝ)
    (hnear : ∀ᶠ t in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ (F t) x ∧ DifferentiableWithinAt ℝ (H t) S x)
    (hD : DifferentiableAt ℝ D x) (hE : DifferentiableWithinAt ℝ E S x)
    (hF : HasDerivAt (fun t => F t x) (D x) 0)
    (hH : HasDerivAt (fun t => H t x) (E x) 0)
    (hFjet : HasDerivAt (fun t => fderiv ℝ (F t) x) (fderiv ℝ D x) 0)
    (hHjet : HasDerivAt (fun t => fderivWithin ℝ (H t) S x)
      (fderivWithin ℝ E S x) 0) :
    HasDerivAt (fun t => F t x - H t x) ((D - E) x) 0 ∧
    HasDerivAt (fun t => fderivWithin ℝ (fun y => F t y - H t y) S x)
      (fderivWithin ℝ (D - E) S x) 0 := by
  have heq :
      (fun t => fderivWithin ℝ (fun y => F t y - H t y) S x) =ᶠ[𝓝 (0 : ℝ)]
        (fun t => fderiv ℝ (F t) x - fderivWithin ℝ (H t) S x) := by
    filter_upwards [hnear] with t ht
    change fderivWithin ℝ (F t - H t) S x = _
    rw [fderivWithin_sub hUD ht.1.differentiableWithinAt ht.2,
      ht.1.fderivWithin hUD]
  constructor
  · exact hF.sub hH
  · rw [fderivWithin_sub hUD hD.differentiableWithinAt hE, hD.fderivWithin hUD]
    exact heq.hasDerivAt_iff.mpr (hFjet.sub hHjet)

end PlanarArxiv.Construction.TransportData
