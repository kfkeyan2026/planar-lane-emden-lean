import MatchingSystem

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set RadialShooting
open scoped BigOperators
namespace RadialPower.MatchingExchange
open Matching
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- One literal component of the finite matching system, with its actual
amplitudes, scales and source-integral tail coefficients left as data. -/
def coefficientMatchingComponent {n : ℕ} (q : ℝ)
    (A L α c : Fin n→ℝ) (R : E→ℝ) (G : E→E→ℝ) (ξ : Fin n→E) (i : Fin n) : ℝ :=
  q+c i-α i*L i+2*Real.pi*α i*R (ξ i)-
    2*Real.pi*∑j∈Finset.univ.erase i,(A j/A i)*α j*G (ξ i) (ξ j)

theorem coefficient_matching_component_scale {n : ℕ} (q : ℝ)
    (A L α c D l : Fin n→ℝ) (hA : ∀i,A i≠0) (hD : ∀i,D i≠0)
    (R : E→ℝ) (G : E→E→ℝ) (ξ : Fin n→E) (i : Fin n) :
    coefficientMatchingComponent q (fun j=>A j*D j) (fun j=>L j-l j)
      (fun j=>α j/D j) (fun j=>(c j+q-α j*l j)/D j-q) R G ξ i=
      coefficientMatchingComponent q A L α c R G ξ i/D i := by
  have hsum : (∑j∈Finset.univ.erase i,
      ((A j*D j)/(A i*D i))*(α j/D j)*G (ξ i) (ξ j))=
      (∑j∈Finset.univ.erase i,(A j/A i)*α j*G (ξ i) (ξ j))/D i := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _hj
    field_simp [hA i,hD i,hD j]
  dsimp only [coefficientMatchingComponent]
  rw [hsum]
  ring

theorem matchingSystem_eq_coefficient_components {n : ℕ}
    (p κ : ℝ) (R : E→ℝ) (G : E→E→ℝ) (ξ : Fin n→E) (z : Fin n→ℝ×ℝ) (i : Fin n) :
    let L := fun j=>p*ProjectionCell.concentrationRate κ+(z j).1
    let A := fun j=>ProjectionCell.amplitudeU p (κ*p) (L j)
    let B := fun j=>ProjectionCell.amplitudeV p (κ*p) (L j)
    matchingSystem p κ R G ξ z i=
      (coefficientMatchingComponent (κ*p) A L
        (fun j=>(shiftedCoefficient p κ (z j).2).1.1)
        (fun j=>(shiftedCoefficient p κ (z j).2).2.1) R G ξ i,
       coefficientMatchingComponent p B L
        (fun j=>(shiftedCoefficient p κ (z j).2).1.2)
        (fun j=>(shiftedCoefficient p κ (z j).2).2.2) R G ξ i) := by
  rfl

end RadialPower.MatchingExchange
