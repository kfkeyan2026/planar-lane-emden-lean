import FiniteExpansionMomentCompactC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology
noncomputable section

namespace RadialPower

/-- Compact gluing of a monotone quantitative property retains all of its
spatial and jet-order quantifiers while selecting one parameter cutoff. -/
theorem compact_uniform_positive_property {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (Q : ℝ → X → ℝ → Prop)
    (hmono : ∀ {C D : ℝ}, C ≤ D → ∀ x ρ, Q C x ρ → Q D x ρ)
    (hlocal : ∀ x ∈ K, ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ᶠ y in 𝓝 x, ∀ ρ ∈ Ioc 0 δ, Q C y ρ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ x ∈ K, ∀ ρ ∈ Ioc 0 δ, Q C x ρ := by
  classical
  choose δ C hδ hC hbound using fun x : K => hlocal x x.2
  let U : K → Set X := fun x => {y | ∀ ρ ∈ Ioc 0 (δ x), Q (C x) y ρ}
  obtain ⟨t,ht⟩ := hK.elim_nhds_subcover' (fun x hx => U ⟨x,hx⟩)
    (fun x hx => hbound ⟨x,hx⟩)
  have hcommon : ∀ a : Finset K, ∃ d c : ℝ, 0 < d ∧ 0 < c ∧
      ∀ x ∈ a, d ≤ δ x ∧ C x ≤ c := by
    intro a
    induction a using Finset.induction_on with
    | empty => exact ⟨1,1,by norm_num,by norm_num,by simp⟩
    | @insert x a hxa ih =>
      obtain ⟨d,c,hd,hc,hh⟩ := ih
      refine ⟨min d (δ x),max c (C x),lt_min hd (hδ x),lt_of_lt_of_le hc (le_max_left _ _),?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact ⟨min_le_right _ _,le_max_right _ _⟩
      · exact ⟨(min_le_left _ _).trans (hh y hy).1,(hh y hy).2.trans (le_max_left _ _)⟩
  obtain ⟨d,c,hd,hc,hh⟩ := hcommon t
  refine ⟨d,c,hd,hc,?_⟩
  intro x hx ρ hρ
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (ht hx)
  exact hmono (hh y hy).2 x ρ (hxy ρ ⟨hρ.1,hρ.2.trans (hh y hy).1⟩)

end RadialPower

#print axioms RadialPower.compact_uniform_positive_property
