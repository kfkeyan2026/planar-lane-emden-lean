import Mathlib

set_option autoImplicit false

namespace RadialPower.LinearInverse

noncomputable section

theorem finite_common_subsequence {ι A : Type*} [Fintype ι]
    (R : ι → (ℕ → ℕ) → A → Prop)
    (hstable : ∀ i φ a, R i φ a → ∀ ψ, StrictMono ψ → R i (φ ∘ ψ) a)
    (hex : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ i : ι,
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ a : A, R i (φ ∘ ψ) a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i : ι, ∃ a : A, R i φ a := by
  classical
  have hfinite : ∀ s : Finset ι,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s, ∃ a : A, R i φ a := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨id, strictMono_id, ?_⟩
        intro i hi
        simp at hi
    | @insert i s _hi ih =>
        rcases ih with ⟨φ, hφ, hold⟩
        rcases hex φ hφ i with ⟨ψ, hψ, a, ha⟩
        refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with hji | hjs
        · subst j
          exact ⟨a, ha⟩
        · rcases hold j hjs with ⟨b, hb⟩
          exact ⟨b, hstable j φ b hb ψ hψ⟩
  rcases hfinite Finset.univ with ⟨φ, hφ, hall⟩
  refine ⟨φ, hφ, ?_⟩
  intro i
  exact hall i (Finset.mem_univ i)

end

end RadialPower.LinearInverse
