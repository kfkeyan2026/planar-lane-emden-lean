import Mathlib

set_option autoImplicit false

namespace RadialPower.ProjectedLinear

open Filter

theorem countable_compact_subsequence
    {X : ℕ → Type*} [∀ k, MetricSpace (X k)]
    (K : ∀ k, Set (X k))
    (hK : ∀ k, IsCompact (K k))
    (x : ℕ → ∀ k, X k)
    (hx : ∀ n k, x n k ∈ K k) :
    ∃ y : ∀ k, X k, (∀ k, y k ∈ K k) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ k, Tendsto (fun n => x (φ n) k) Filter.atTop (nhds (y k)) := by
  have hcompact :
      IsCompact {y : ∀ k, X k | ∀ k, y k ∈ K k} :=
    isCompact_pi_infinite hK
  obtain ⟨y, hy, φ, hφ, hlim⟩ :=
    hcompact.tendsto_subseq (x := x) (fun n => hx n)
  refine ⟨y, hy, φ, hφ, ?_⟩
  intro k
  simpa only [Function.comp_def] using
    ((continuous_apply k).tendsto y).comp hlim

end RadialPower.ProjectedLinear
