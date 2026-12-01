import MatchingSystem

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set
open scoped BigOperators
namespace RadialPower.ReducedEquations
open Matching
local notation "E" => EuclideanSpace ℝ (Fin 2)

def interactionEnergy {N:ℕ} (R:E→ℝ) (G:E→E→ℝ) (ξ:Fin N→E) : ℝ :=
  ∑i,configurationPhi R G ξ i

theorem configurationPhi_update_self {N:ℕ} (R:E→ℝ) (G:E→E→ℝ)
    (ξ:Fin N→E) (i:Fin N) (x:E) :
    configurationPhi R G (Function.update ξ i x) i=
      R x-∑j∈Finset.univ.erase i,G x (ξ j) := by
  classical
  unfold configurationPhi
  simp only [Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem configurationPhi_update_other {N:ℕ} (R:E→ℝ) (G:E→E→ℝ)
    (ξ:Fin N→E) (i j:Fin N) (hji:j≠i) (x:E) :
    configurationPhi R G (Function.update ξ i x) j=
      configurationPhi R G ξ j-G (ξ j) x+G (ξ j) (ξ i) := by
  classical
  have hi:i∈Finset.univ.erase j:=Finset.mem_erase.mpr ⟨hji.symm,Finset.mem_univ _⟩
  have hnew := Finset.add_sum_erase (Finset.univ.erase j)
    (fun k=>G (ξ j) (Function.update ξ i x k)) hi
  have hold := Finset.add_sum_erase (Finset.univ.erase j) (fun k=>G (ξ j) (ξ k)) hi
  have he : (∑k∈(Finset.univ.erase j).erase i,G (ξ j) (Function.update ξ i x k))=
      ∑k∈(Finset.univ.erase j).erase i,G (ξ j) (ξ k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  simp only [Function.update_self] at hnew
  unfold configurationPhi
  rw [Function.update_of_ne hji,←hnew,he,←hold]
  ring

/-- The finite interaction energy along a single moving center. Both
ordered Green interactions are retained explicitly before symmetry. -/
theorem interactionEnergy_update {N:ℕ} (R:E→ℝ) (G:E→E→ℝ)
    (ξ:Fin N→E) (i:Fin N) (x:E) :
    interactionEnergy R G (Function.update ξ i x)=
      R x-(∑j∈Finset.univ.erase i,G x (ξ j))-
        (∑j∈Finset.univ.erase i,G (ξ j) x)+
        (∑j∈Finset.univ.erase i,(configurationPhi R G ξ j+G (ξ j) (ξ i))) := by
  classical
  unfold interactionEnergy
  rw [←Finset.add_sum_erase Finset.univ (fun j=>configurationPhi R G (Function.update ξ i x) j)
    (Finset.mem_univ i),configurationPhi_update_self]
  have he : (∑j∈Finset.univ.erase i,configurationPhi R G (Function.update ξ i x) j)=
      ∑j∈Finset.univ.erase i,(configurationPhi R G ξ j-G (ξ j) x+G (ξ j) (ξ i)) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact configurationPhi_update_other R G ξ i j (Finset.mem_erase.mp hj).1 x
  rw [he]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

end RadialPower.ReducedEquations
