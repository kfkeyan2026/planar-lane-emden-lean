import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter
open scoped Topology
namespace EndpointExhaustion

/-- Compactness upgrades genuine sequential convergence, including a varying
parameter, to a common threshold. No continuity of the error itself is needed. -/
theorem uniform_threshold_of_compact_sequences
    {T : Type*} [TopologicalSpace T] [FirstCountableTopology T] [CompactSpace T]
    (P : ℝ) (error : ℝ → T → ℝ)
    (hseq : ∀ (p : ℕ → ℝ), (∀ n, P ≤ p n) → Tendsto p atTop atTop →
      ∀ (t : ℕ → T) (t₀ : T), Tendsto t atTop (𝓝 t₀) →
        Tendsto (fun n => error (p n) (t n)) atTop (𝓝 0)) :
    ∀ ε > 0, ∃ Q : ℝ, P ≤ Q ∧ ∀ p, Q ≤ p → ∀ t, error p t < ε := by
  classical
  intro ε hε
  by_contra hn
  push Not at hn
  have hex (n : ℕ) : ∃ p : ℝ, max P (n : ℝ) ≤ p ∧ ∃ t : T, ε ≤ error p t :=
    hn (max P (n : ℝ)) (le_max_left _ _)
  choose p hp t ht using hex
  have hpl : Tendsto p atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_right P (n : ℝ)).trans (hp n))
      tendsto_natCast_atTop_atTop
  obtain ⟨t₀, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq t
  have he := hseq (p ∘ φ)
    (fun n => (le_max_left P (φ n : ℝ)).trans (hp (φ n)))
    (hpl.comp hφ.tendsto_atTop) (t ∘ φ) t₀ hlim
  have hel : ∀ᶠ n in atTop, error (p (φ n)) (t (φ n)) < ε :=
    he.eventually (gt_mem_nhds hε)
  obtain ⟨n, hn⟩ := hel.exists
  exact (not_lt_of_ge (ht (φ n))) hn

end EndpointExhaustion
