import DiskEndpointInnerCompactControl

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter
open scoped Topology
namespace DiskEndpointInner

theorem compact_parameter_tendsto {τ : ℕ → ℝ} {T σ : ℝ}
    (hτ : ∀ᶠn in atTop,τ n ∈ Icc 0 T)
    (hunique : ∀j : ℕ → ℕ,Tendsto j atTop atTop → ∀γ∈Icc 0 T,
      Tendsto (τ ∘ j) atTop (𝓝 γ) → γ=σ) :
    Tendsto τ atTop (𝓝 σ) := by
  classical
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε,hε,hbad⟩ := hnot
  choose j hj hb using hbad
  have hjt : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  have hjmem : ∀ᶠn in atTop,τ (j n)∈Icc 0 T := hjt.eventually hτ
  obtain ⟨γ,hγ,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq' hjmem.frequently
  have heq := hunique (j ∘ φ) (hjt.comp hφ.tendsto_atTop) γ hγ hlim
  subst γ
  obtain ⟨n,hn⟩ := (hlim.eventually (Metric.ball_mem_nhds σ hε)).exists
  exact (not_lt_of_ge (hb (φ n))) hn

end DiskEndpointInner
