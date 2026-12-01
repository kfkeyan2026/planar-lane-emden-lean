import MatchingComplete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped BigOperators
namespace RadialPower.Geometric
open Matching ProjectionCell MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The literal geometric error, with the spatial point first in both kernels. -/
def geometricError {n : ℕ} (A b : Fin n → ℝ)
    (H G : Plane → Plane → ℝ) (R : Plane → ℝ)
    (ξ : Fin n → Plane) (i : Fin n) (x : Plane) : ℝ :=
  -2*Real.pi*b i*(H x (ξ i)-R (ξ i))+
    2*Real.pi*∑ j ∈ Finset.univ.erase i,
      (A j/A i)*b j*(G x (ξ j)-G (ξ i) (ξ j))

theorem geometricError_center {n : ℕ} (A b : Fin n → ℝ)
    (H G : Plane → Plane → ℝ) (R : Plane → ℝ)
    (ξ : Fin n → Plane) (i : Fin n) (hR : H (ξ i) (ξ i)=R (ξ i)) :
    geometricError A b H G R ξ i (ξ i)=0 := by
  simp [geometricError,hR]

def actualErrorU {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (p κ : ℝ) (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) : Fin n → Plane → ℝ :=
  geometricError (fun j=>amplitudeU p (κ*p) (p*concentrationRate κ+(z j).1))
    (fun j=>(shiftedCoefficient p κ (z j).2).1.1)
    (fun x y=>regularPartJoint hΩ hΩb hgraph (x,y))
    (fun x y=>canonicalGreen hΩ hΩb hgraph (x,y))
    (canonicalRobin hΩ hΩb hgraph) ξ

def actualErrorV {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (p κ : ℝ) (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) : Fin n → Plane → ℝ :=
  geometricError (fun j=>amplitudeV p (κ*p) (p*concentrationRate κ+(z j).1))
    (fun j=>(shiftedCoefficient p κ (z j).2).1.2)
    (fun x y=>regularPartJoint hΩ hΩb hgraph (x,y))
    (fun x y=>canonicalGreen hΩ hΩb hgraph (x,y))
    (canonicalRobin hΩ hΩb hgraph) ξ

theorem actual_errors_center {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (p κ : ℝ) (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) (i : Fin n) :
    actualErrorU hΩ hΩb hgraph p κ ξ z i (ξ i)=0 ∧
    actualErrorV hΩ hΩb hgraph p κ ξ z i (ξ i)=0 := by
  constructor <;> exact geometricError_center _ _ _ _ _ _ _ rfl

end RadialPower.Geometric
