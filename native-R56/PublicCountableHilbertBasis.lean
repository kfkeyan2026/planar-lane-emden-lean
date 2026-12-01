import Mathlib

set_option linter.deprecated false
namespace PublicCountableHilbertBasis
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {J : Type*}

theorem index_countable [TopologicalSpace.SeparableSpace H]
    (b : HilbertBasis J ℝ H) : Countable J := by
  classical
  have hb := b.orthonormal
  have hsep : ∀ i j : J, i ≠ j → 1 ≤ dist (b i) (b j) := by
    intro i j hij
    have hi : ‖b i‖ = 1 := hb.norm_eq_one i
    have hij' : ⟪b i, b j⟫_ℝ = 0 := by
      have h := (orthonormal_iff_ite.mp hb) i j
      simpa [hij] using h
    have hinner : ⟪b i, b i - b j⟫_ℝ = 1 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hi, hij']
      norm_num
    have hle := abs_real_inner_le_norm (b i) (b i - b j)
    simpa [hinner, hi, dist_eq_norm] using hle
  have hdense : ∃ s : Set H, s.Countable ∧ Dense s := by
    exact TopologicalSpace.SeparableSpace.exists_countable_dense
  obtain ⟨s, hs, hd⟩ := hdense
  have hnear : ∀ i : J, ∃ x : s, dist (b i) x < (1 : ℝ) / 3 := by
    intro i
    have hmem : b i ∈ closure s := hd (b i)
    obtain ⟨x, hx, hdist⟩ :=
      Metric.mem_closure_iff.mp hmem (1 / 3) (by norm_num)
    exact ⟨⟨x, hx⟩, by simpa only [dist_comm] using hdist⟩
  choose f hf using hnear
  have hfinj : Function.Injective f := by
    intro i j heq
    by_contra hij
    have hleft := hf i
    have hright := hf j
    rw [← heq, dist_comm (b j) (↑(f i) : H)] at hright
    have htri := dist_triangle (b i) (↑(f i) : H) (b j)
    linarith [hsep i j hij]
  let : Countable s := hs.to_subtype
  exact hfinj.countable

theorem index_infinite (b : HilbertBasis J ℝ H)
    (hH : ¬ FiniteDimensional ℝ H) : Infinite J := by
  classical
  apply not_finite_iff_infinite.mp
  intro hf
  let : Finite J := hf
  let : Fintype J := Fintype.ofFinite J
  exact hH (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)

noncomputable def indexEquivNat [TopologicalSpace.SeparableSpace H]
    (b : HilbertBasis J ℝ H) (hH : ¬ FiniteDimensional ℝ H) : J ≃ ℕ := by
  classical
  letI : Countable J := index_countable b
  letI : Infinite J := index_infinite b hH
  have hNat : ∃ f : J → ℕ, Function.Injective f := by
    exact exists_injective_nat J
  let f : J ↪ ℕ := ⟨Classical.choose hNat, Classical.choose_spec hNat⟩
  let g : ℕ ↪ J := Infinite.natEmbedding J
  exact Classical.choice (Function.Embedding.antisymm f g)

theorem exists_nat_basis [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (b : HilbertBasis J ℝ H) (hH : ¬ FiniteDimensional ℝ H) :
    ∃ (e : J ≃ ℕ) (c : HilbertBasis ℕ ℝ H), ∀ n, c n = b (e.symm n) := by
  classical
  let e := indexEquivNat b hH
  let v : ℕ → H := fun n => b (e.symm n)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro m n
    change ⟪b (e.symm m), b (e.symm n)⟫_ℝ = if m = n then 1 else 0
    rw [(orthonormal_iff_ite.mp b.orthonormal) (e.symm m) (e.symm n)]
    simp only [e.symm.injective.eq_iff]
  have hrange : Set.range v = Set.range b := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨e.symm n, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨e j, by simp [v]⟩
  let c : HilbertBasis ℕ ℝ H := HilbertBasis.mk hv (by
    rw [hrange]
    rw [b.dense_span])
  refine ⟨e, c, fun n => ?_⟩
  change c n = v n
  dsimp only [c]
  simp [HilbertBasis.coe_mk]
  
end PublicCountableHilbertBasis
