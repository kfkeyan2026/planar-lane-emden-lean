import TransportCutoffVelocityBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace RadialPower.Matching
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The coordinate direction associated to the manuscript index ν=(i,ℓ). -/
def configurationCoordinateDirection {n : ℕ} (i : Fin n) (l : Fin 2) : Fin n → Plane :=
  Pi.single i (EuclideanSpace.basisFun (Fin 2) ℝ l)

theorem configurationCoordinateDirection_norm {n : ℕ} (i : Fin n) (l : Fin 2) :
    ‖configurationCoordinateDirection i l‖=1 := by
  simp [configurationCoordinateDirection, Pi.norm_single]

/-- For a single coordinate direction the general finite velocity is
exactly the manuscript's ζ_i e_ℓ, with no contributions from other cores. -/
theorem configurationTransportVelocity_coordinate {n : ℕ}
    (ζ : ℝ→ℝ) (ξ : Fin n→Plane) (i : Fin n) (l : Fin 2) (x : Plane) :
    configurationTransportVelocity ζ ξ (configurationCoordinateDirection i l) x =
      ζ ‖x-ξ i‖ • EuclideanSpace.basisFun (Fin 2) ℝ l := by
  classical
  unfold configurationTransportVelocity configurationCoordinateDirection
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

/-- The path used in all quantified transport estimates is literally
the coordinate-center translation with spatial velocity ζ_i e_ℓ. -/
theorem coordinate_transport_curve_eq {n : ℕ}
    (F : (Fin n→Plane)→Plane→ℝ) (ζ : ℝ→ℝ) (ξ : Fin n→Plane)
    (i : Fin n) (l : Fin 2) (x : Plane) :
    (fun t : ℝ=>F (ξ+t • configurationCoordinateDirection i l)
      (x+t • configurationTransportVelocity ζ ξ (configurationCoordinateDirection i l) x)) =
    (fun t : ℝ=>F (ξ+t • configurationCoordinateDirection i l)
      (x+t • (ζ ‖x-ξ i‖ • EuclideanSpace.basisFun (Fin 2) ℝ l))) := by
  rw [configurationTransportVelocity_coordinate]

end RadialPower.Matching
