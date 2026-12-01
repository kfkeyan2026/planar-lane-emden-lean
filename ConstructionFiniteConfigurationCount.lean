import ConstructionConfigurationSeparationOnDomain

set_option autoImplicit false
noncomputable section
open Set
namespace RadialPower.CenterSelection
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Finitely many distinct unordered concentration sets give one common
threshold and genuinely distinct solutions when restricted to Omega. -/
theorem finite_distinct_concentration_families
    {J N : ℕ} {Ω : Set E} {k₀ k₁ : ℝ} {ξ : Fin J → Fin N → E}
    (F : (j : Fin J) → PositiveConcentrationFamily Ω k₀ k₁ (ξ j))
    (hξ : Function.Injective (fun j => Set.range (ξ j))) :
    ∃ P : ℝ,0 < P ∧ (∀ j,(F j).P ≤ P) ∧
      ∀ p : ℝ,P ≤ p → ∀ κ : Icc k₀ k₁,
        Function.Injective (fun j : Fin J => fun x : Ω => (F j).U p κ x) := by
  classical
  have hex : ∀ i j : Fin J,∃ Q : ℝ,(F i).P ≤ Q ∧ (F j).P ≤ Q ∧
      ∀ p : ℝ,Q ≤ p → ∀ κ : Icc k₀ k₁,i ≠ j →
        ¬ Set.EqOn ((F i).U p κ) ((F j).U p κ) Ω := by
    intro i j
    by_cases hij : i = j
    · subst j
      exact ⟨(F i).P,le_rfl,le_rfl,fun _ _ _ hn => False.elim (hn rfl)⟩
    · obtain ⟨Q,hQi,hQj,hd⟩ := (F i).distinct_on_domain_of_range_ne (F j)
        (fun he => hij (hξ he))
      exact ⟨Q,hQi,hQj,fun p hp κ _ => hd p hp κ⟩
  choose Q hQi hQj hd using hex
  obtain ⟨R,hR⟩ := (Set.finite_range (fun ij : Fin J × Fin J => Q ij.1 ij.2)).bddAbove
  have hbound (i j : Fin J) : Q i j ≤ max R 1 :=
    (hR (Set.mem_range_self (i,j))).trans (le_max_left _ _)
  refine ⟨max R 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_,?_⟩
  · intro j
    exact (hQi j j).trans (hbound j j)
  · intro p hp κ i j he
    by_contra hij
    apply hd i j p ((hbound i j).trans hp) κ hij
    intro x hx
    exact congrFun he ⟨x,hx⟩

/-- For injective ordered representatives, equality of concentration sets
is exactly relabeling by a permutation, so permutations cannot add count. -/
theorem range_eq_iff_permutation {N : ℕ} {ξ ζ : Fin N → E}
    (hξ : Function.Injective ξ) :
    Set.range ξ = Set.range ζ ↔ ∃ e : Equiv.Perm (Fin N),ξ = ζ ∘ e := by
  classical
  constructor
  · intro hr
    have hex : ∀ i : Fin N,∃ j : Fin N,ζ j = ξ i := by
      intro i
      have hh : ξ i ∈ Set.range ζ := by rw [← hr]; exact Set.mem_range_self i
      exact hh
    choose f hf using hex
    have hinj : Function.Injective f := by
      intro i j hij
      apply hξ
      rw [← hf i,← hf j,hij]
    let e : Equiv.Perm (Fin N) := Equiv.ofBijective f
      ⟨hinj,(Finite.injective_iff_surjective).mp hinj⟩
    exact ⟨e,funext fun i => (hf i).symm⟩
  · rintro ⟨e,rfl⟩
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨e i,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨e.symm j,by simp only [Function.comp_apply,Equiv.apply_symm_apply]⟩

end RadialPower.CenterSelection
