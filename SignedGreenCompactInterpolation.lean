import Mathlib

set_option autoImplicit false

namespace RadialPower.SignedGreen
namespace SignedGreenCompactInterpolation

theorem uniformize_of_isCompact
    {X F : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsCompact S)
    (D : F → X → ℝ) (P : F → ℝ → ℝ → Prop) (beta : ℝ)
    (hlocal : ∀ x ∈ S,
      ∃ U : Set X, ∃ C : ℝ, ∃ tau : ℝ,
        0 < C ∧ 0 < tau ∧ IsOpen U ∧ x ∈ U ∧
        ∀ (f : F) (A H : ℝ),
          0 ≤ A → 0 ≤ H → P f A H →
          ∀ t : ℝ, 0 < t → t ≤ tau →
          ∀ y ∈ S ∩ U,
            D f y ≤ C * (A / t + H * (2 * t) ^ beta * t)) :
    ∃ C : ℝ, ∃ tau : ℝ,
      0 < C ∧ 0 < tau ∧
      ∀ (f : F) (A H : ℝ),
        0 ≤ A → 0 ≤ H → P f A H →
        ∀ t : ℝ, 0 < t → t ≤ tau →
        ∀ y ∈ S,
          D f y ≤ C * (A / t + H * (2 * t) ^ beta * t) := by
  classical
  have hlocal' : ∀ x : S,
      ∃ U : Set X, ∃ C : ℝ, ∃ tau : ℝ,
        0 < C ∧ 0 < tau ∧ IsOpen U ∧ (x : X) ∈ U ∧
        ∀ (f : F) (A H : ℝ),
          0 ≤ A → 0 ≤ H → P f A H →
          ∀ t : ℝ, 0 < t → t ≤ tau →
          ∀ y ∈ S ∩ U,
            D f y ≤ C * (A / t + H * (2 * t) ^ beta * t) :=
    fun x => hlocal x x.property
  choose U C tau hC htau hOpen hmem hbound using hlocal'
  have hcover : S ⊆ ⋃ i : S, U i := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨k, hk⟩ := hS.elim_finite_subcover U hOpen hcover
  have hfinite : ∀ k : Finset S,
      ∃ c r : ℝ, 0 < c ∧ 0 < r ∧
        ∀ i ∈ k, C i ≤ c ∧ r ≤ tau i := by
    intro k'
    induction k' using Finset.induction_on with
    | empty =>
        refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
        intro i hi
        simp at hi
    | @insert a s _ ih =>
        obtain ⟨c, r, hc, hr, hcr⟩ := ih
        refine ⟨max c (C a), min r (tau a),
          lt_of_lt_of_le hc (le_max_left c (C a)),
          lt_min hr (htau a), ?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with hia | his
        · subst i
          exact ⟨le_max_right c (C a), min_le_right r (tau a)⟩
        · obtain ⟨hci, hri⟩ := hcr i his
          exact ⟨hci.trans (le_max_left c (C a)),
            (min_le_left r (tau a)).trans hri⟩
  obtain ⟨c, r, hc, hr, hcr⟩ := hfinite k
  refine ⟨c, r, hc, hr, ?_⟩
  intro f A H hA hH hP t ht htr y hy
  obtain ⟨i, hik, hyi⟩ := Set.mem_iUnion₂.mp (hk hy)
  obtain ⟨hci, hri⟩ := hcr i hik
  have hpow : 0 ≤ (2 * t) ^ beta :=
    Real.rpow_nonneg (by positivity) beta
  have hexpr : 0 ≤ A / t + H * (2 * t) ^ beta * t := by
    positivity
  calc
    D f y ≤ C i * (A / t + H * (2 * t) ^ beta * t) :=
      hbound i f A H hA hH hP t ht (htr.trans hri) y ⟨hy, hyi⟩
    _ ≤ c * (A / t + H * (2 * t) ^ beta * t) :=
      mul_le_mul_of_nonneg_right hci hexpr

end SignedGreenCompactInterpolation
end RadialPower.SignedGreen
