import ProjectionClassicalGlobalJetBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Quantitative gluing constructs one genuine global C2 representative from
actual local representatives of the same weak function. Compatibility and all
true derivative identities are proved from a.e. equality. The single global
constant is chosen before the weak function, local representatives or data size. -/
theorem compact_same_jet_holder_gluing {ι : Type*} {Ω : Set V} (hΩ : IsOpen Ω)
    (hK : IsCompact (closure Ω)) (U : ι → Set V) (hU : ∀ i,IsOpen (U i))
    (hcover : closure Ω⊆⋃ i,U i) (A : ι → ℝ) {α : ℝ} (hα : 0≤α) :
    ∃ C : ℝ,0<C ∧ ∀ (f : V → ℝ) (M : ℝ),0≤M → ∀ v : ι → V → ℝ,
      (∀ i,Continuous (v i)) →
      (∀ i,v i =ᵐ[volume.restrict (Ω∩U i)] f) →
      (∀ i,ContDiffOn ℝ 2 (v i) (closure Ω∩U i)) →
      (∀ i,∀ n : ℕ,n≤2 → ∀ x∈closure Ω∩U i,
        ‖iteratedFDerivWithin ℝ n (v i) (closure Ω∩U i) x‖≤A i*M) →
      (∀ i,∀ n : ℕ,n≤2 → ∀ x∈closure Ω∩U i,∀ y∈closure Ω∩U i,
        ‖iteratedFDerivWithin ℝ n (v i) (closure Ω∩U i) x-
          iteratedFDerivWithin ℝ n (v i) (closure Ω∩U i) y‖≤A i*M*dist x y^α) →
      ∃ g : V → ℝ,ContDiffOn ℝ 2 g (closure Ω) ∧
        (g =ᵐ[volume.restrict Ω] f) ∧
        ∀ n : ℕ,n≤2 → (∀ x∈closure Ω,‖iteratedFDerivWithin ℝ n g (closure Ω) x‖≤C*M) ∧
          ∀ x∈closure Ω,∀ y∈closure Ω,
            ‖iteratedFDerivWithin ℝ n g (closure Ω) x-
              iteratedFDerivWithin ℝ n g (closure Ω) y‖≤C*M*dist x y^α := by
  classical
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover U hU hcover
  let J := {i // i∈t}
  have hc : closure Ω⊆⋃ i : J,U i.val := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hit,hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hit⟩,hxi⟩
  obtain ⟨C,hC,hb⟩ := compact_actual_within_jets_bound hK
    (fun i : J => U i.val) (fun i => hU i.val) hc (fun i => A i.val) hα
  refine ⟨C,hC,?_⟩
  intro f M hM v hv ha hcn hs hh
  obtain ⟨g,hg,hga,he,_,_⟩ := exists_same_jet_gluing_of_ae_patch_representatives hΩ
    (fun i : J => U i.val) (fun i => hU i.val) hc (fun i => v i.val)
    (fun i => hv i.val) (fun i => ha i.val) (fun i => hcn i.val)
  exact ⟨g,hg,hga,hb 2 g (fun i => v i.val) M hM he
    (fun i => hs i.val) (fun i => hh i.val)⟩

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
