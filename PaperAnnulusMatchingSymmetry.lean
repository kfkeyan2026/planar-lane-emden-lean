import PaperAnnulusGreenIsometry
import PaperConstructionMatching
import ReducedInteractionAlgebra

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped BigOperators
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.NormalizedBoundary RadialPower RadialPower.Matching RadialPower.ReducedEquations
open PlanarArxiv.Construction RadialShooting RadialPower.ProjectionCell
local notation "E" => PlanarPDE.Plane

theorem erase_sum_perm {N:ℕ} (σ:Equiv.Perm (Fin N)) (i:Fin N) (f:Fin N→ℝ):
    (∑j∈Finset.univ.erase i,f (σ j))=∑j∈Finset.univ.erase (σ i),f j := by
  have h₁:=Finset.sum_erase_add (Finset.univ:Finset (Fin N)) (fun j=>f (σ j)) (Finset.mem_univ i)
  have h₂:=Finset.sum_erase_add (Finset.univ:Finset (Fin N)) f (Finset.mem_univ (σ i))
  rw [Equiv.sum_comp σ f] at h₁
  linarith

theorem matching_coordinates_equivariant {N:ℕ} (p κ:ℝ) (R:E→ℝ) (G:E→E→ℝ)
    (ξ ξ':Fin N→E) (σ:Equiv.Perm (Fin N)) (hR:∀i,R (ξ' i)=R (ξ (σ i)))
    (hG:∀i j,G (ξ' i) (ξ' j)=G (ξ (σ i)) (ξ (σ j))) (z:Fin N→ℝ×ℝ) :
    leadingConfiguration κ R G ξ'=(leadingConfiguration κ R G ξ)∘σ ∧
      matchingSystem p κ R G ξ' (z∘σ)=(matchingSystem p κ R G ξ z)∘σ := by
  constructor
  · funext i
    simp only [leadingConfiguration,configurationPhi,Function.comp_apply,hR,hG]
    rw [erase_sum_perm σ i (fun j=>G (ξ (σ i)) (ξ j))]
  · funext i
    let L:=fun j=>p*concentrationRate κ+(z j).1
    let A:=fun j=>amplitudeU p (κ*p) (L j)
    let B:=fun j=>amplitudeV p (κ*p) (L j)
    have hU:=erase_sum_perm σ i (fun j=>A j/A (σ i)*(shiftedCoefficient p κ (z j).2).1.1*G (ξ (σ i)) (ξ j))
    have hV:=erase_sum_perm σ i (fun j=>B j/B (σ i)*(shiftedCoefficient p κ (z j).2).1.2*G (ξ (σ i)) (ξ j))
    dsimp only [A,B,L] at hU hV
    simp only [matchingSystem,Function.comp_apply,hR,hG]
    rw [hU,hV]

/-- Matching roots in the actual unit tube transform by relabeling
under any orthogonal symmetry of the domain. -/
theorem actual_matched_parameters_equivariant {N:ℕ} (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (e:E≃ₗᵢ[ℝ]E)
    (he:∀x,x∈D.region↔e x∈D.region) (σ:Equiv.Perm (Fin N))
    (ξ:Fin N→E) (ha:∀i,ξ i∈D.region) (p κ:ℝ) (z z':Fin N→ℝ×ℝ):
    let hb:=D.compact.isBounded.subset subset_closure
    let R:=canonicalRobin D.isOpen hb hg
    let G:=fun x y=>canonicalGreen D.isOpen hb hg (x,y)
    let ξ':=fun i=>e (ξ (σ i))
    ‖z-leadingConfiguration κ R G ξ‖≤1→matchingSystem p κ R G ξ z=0→
    (∀w:Fin N→ℝ×ℝ,‖w-leadingConfiguration κ R G ξ'‖≤1→matchingSystem p κ R G ξ' w=0→w=z')→
    z'=z∘σ := by
  intro hb R G ξ' hnear hzero hun
  have hR (i:Fin N):R (ξ' i)=R (ξ (σ i)):=by
    dsimp only [R,ξ']
    rw [canonicalRobin_eq_actual D hg ((he _).mp (ha _)),canonicalRobin_eq_actual D hg (ha _)]
    exact robin_isometry D hg e he (ha _)
  have hG (i j:Fin N):G (ξ' i) (ξ' j)=G (ξ (σ i)) (ξ (σ j)):=by
    dsimp only [G,ξ']
    rw [canonicalGreen_eq_actual D hg ((he _).mp (ha _)),canonicalGreen_eq_actual D hg (ha _)]
    exact green_isometry D hg e he (ha _) (subset_closure (ha _))
  obtain ⟨hl,hm⟩:=matching_coordinates_equivariant p κ R G ξ ξ' σ hR hG z
  symm
  apply hun
  · rw [hl,pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mp hnear (σ i)
  · rw [hm,hzero]
    rfl

end PlanarArxiv.AnnularGreen
