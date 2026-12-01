import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

set_option autoImplicit false
open Set Filter
open scoped Topology
noncomputable section

namespace RadialPower

/-- Local bounds with one constant on a whole parameter neighborhood give
one reciprocal-parameter range and one constant on any compact set. -/
theorem compact_uniform_quadratic_remainder {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (R : X → ℝ → ℝ)
    (hlocal : ∀ x ∈ K, ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ᶠ y in 𝓝 x, ∀ ρ ∈ Icc 0 δ, R y ρ ≤ C*ρ^2) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ x ∈ K, ∀ ρ ∈ Icc 0 δ,
      R x ρ ≤ C*ρ^2 := by
  classical
  choose δ C hδ hC hbound using fun x : K => hlocal x x.2
  let U : K → Set X := fun x => {y | ∀ ρ ∈ Icc 0 (δ x), R y ρ ≤ C x*ρ^2}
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
  have hxy' := hxy ρ ⟨hρ.1,hρ.2.trans (hh y hy).1⟩
  exact hxy'.trans (mul_le_mul_of_nonneg_right (hh y hy).2 (sq_nonneg ρ))

end RadialPower

#print axioms RadialPower.compact_uniform_quadratic_remainder
