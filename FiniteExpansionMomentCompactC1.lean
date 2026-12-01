import FiniteExpansionMomentLocalC1
import FiniteExpansionConstructedFamily

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- Compact gluing retains both an actual regularity property and the
quantitative remainder, with one common positive reciprocal range. -/
theorem compact_uniform_positive_quadratic_bound {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (Q : X → ℝ → Prop) (R : X → ℝ → ℝ)
    (hlocal : ∀ x ∈ K, ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ᶠ y in 𝓝 x, ∀ ρ ∈ Ioc 0 δ, Q y ρ ∧ R y ρ ≤ C*ρ^2) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ x ∈ K, ∀ ρ ∈ Ioc 0 δ,
      Q x ρ ∧ R x ρ ≤ C*ρ^2 := by
  classical
  choose δ C hδ hC hbound using fun x : K => hlocal x x.2
  let U : K → Set X := fun x => {y | ∀ ρ ∈ Ioc 0 (δ x), Q y ρ ∧ R y ρ ≤ C x*ρ^2}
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
  exact ⟨hxy'.1,hxy'.2.trans (mul_le_mul_of_nonneg_right (hh y hy).2 (sq_nonneg ρ))⟩

theorem finite_moment_C1_remainder_compact
    (family : ∀ s, RadialShooting.Solution s) {K : Set (ℝ×ℝ)}
    (hK : IsCompact K)
    (hparameters : ∀ p ∈ K, 0 < p.1 ∧ p.2 ∈ finiteMassParameters family) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ p ∈ K, ∀ ρ ∈ Ioc 0 δ,
      DifferentiableAt ℝ (finiteMomentMap ρ p.1) p.2 ∧
      momentC1Remainder family p ρ ≤ C*ρ^2 := by
  apply compact_uniform_positive_quadratic_bound hK
  intro p hp
  exact finite_moment_C1_remainder_local family (hparameters p hp).2 (hparameters p hp).1

theorem ExpansionParameterInterval.uniform_moment_C1_remainder
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ κ ∈ Icc k₀ k₁, ∀ s ∈ Icc l u,
      ∀ ρ ∈ Ioc 0 δ,
      1 < 1/ρ ∧ 1 < κ/ρ ∧
      DifferentiableAt ℝ (finiteMomentMap ρ κ) s ∧
      momentC1Remainder globalSolution (κ,s) ρ ≤ C*ρ^2 := by
  obtain ⟨δ,C,hδ,hC,hbound⟩ := finite_moment_C1_remainder_compact globalSolution
    (K := Icc k₀ k₁ ×ˢ Icc l u) (isCompact_Icc.prod isCompact_Icc)
    (fun p hp => ⟨hk₀.trans_le hp.1.1,hJ.finite hp.2⟩)
  refine ⟨min δ (min (1/2) (k₀/2)),C,
    lt_min hδ (lt_min (by norm_num) (half_pos hk₀)),hC,?_⟩
  intro κ hκ s hs ρ hρ
  have hρ1 : ρ ≤ 1/2 := (hρ.2.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρκ : ρ ≤ k₀/2 := (hρ.2.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hp : 1 < 1/ρ := (lt_div_iff₀ hρ.1).mpr (by linarith)
  have hq : 1 < κ/ρ := (lt_div_iff₀ hρ.1).mpr (by linarith [hκ.1])
  exact ⟨hp,hq,hbound (κ,s) ⟨hκ,hs⟩ ρ ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩⟩

end RadialPower

#print axioms RadialPower.finite_moment_C1_remainder_compact
#print axioms RadialPower.ExpansionParameterInterval.uniform_moment_C1_remainder
