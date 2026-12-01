import PaperConstructionGreenData
import GeometricErrors

/-! R56 GeometricErrors transplanted to the genuine C2 Perron construction data.
Generic radial cells and finite-sum algebra are reused unchanged; the original
source is retained and its author/license attribution is preserved. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped BigOperators
namespace PlanarArxiv.Construction
open RadialPower.Matching RadialPower.ProjectionCell RadialPower.Geometric
open PlanarPDE.NormalizedBoundary
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def actualErrorU {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) : Fin n → Plane → ℝ :=
  geometricError (fun j=>amplitudeU p (κ*p) (p*concentrationRate κ+(z j).1))
    (fun j=>(shiftedCoefficient p κ (z j).2).1.1)
    (fun x y=>regularPartJoint hΩ hΩb hgraph (x,y))
    (fun x y=>canonicalGreen hΩ hΩb hgraph (x,y))
    (canonicalRobin hΩ hΩb hgraph) ξ

def actualErrorV {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) : Fin n → Plane → ℝ :=
  geometricError (fun j=>amplitudeV p (κ*p) (p*concentrationRate κ+(z j).1))
    (fun j=>(shiftedCoefficient p κ (z j).2).1.2)
    (fun x y=>regularPartJoint hΩ hΩb hgraph (x,y))
    (fun x y=>canonicalGreen hΩ hΩb hgraph (x,y))
    (canonicalRobin hΩ hΩb hgraph) ξ

theorem actual_errors_center {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) (i : Fin n) :
    actualErrorU hΩ hΩb hgraph p κ ξ z i (ξ i)=0 ∧
    actualErrorV hΩ hΩb hgraph p κ ξ z i (ξ i)=0 := by
  constructor <;> exact geometricError_center _ _ _ _ _ _ _ rfl

end PlanarArxiv.Construction
