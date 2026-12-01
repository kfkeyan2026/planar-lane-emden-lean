import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Set Filter Metric
open scoped Topology

namespace RadialPower.ReducedC1

theorem exterior_product_neighborhood
    {T E : Type*} [TopologicalSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {Ω : Set E} (hΩ : IsOpen Ω)
    (ξ : T → Fin N → E) {t₀ : T} {x₀ : E}
    (hξ : ContinuousAt ξ t₀) (hx : x₀ ∈ Ω) {r₀ : ℝ}
    (hfar : ∀ i : Fin N, r₀ < ‖x₀ - ξ t₀ i‖) :
    ∃ r : ℝ, 0 < r ∧ ∃ S : Set T,
      S ∈ 𝓝 t₀ ∧ ball x₀ (2 * r) ⊆ Ω ∧
        ∀ t ∈ S, ∀ x ∈ ball x₀ (2 * r),
          ∀ i : Fin N, r₀ < ‖x - ξ t i‖ := by
  have hcoord (i : Fin N) :
      ContinuousAt (fun p : T × E => ξ p.1 i) (t₀, x₀) := by
    have hi : ContinuousAt (fun t : T => ξ t i) t₀ :=
      (continuousAt_apply i (ξ t₀)).comp hξ
    exact ContinuousAt.comp
      (f := (Prod.fst : T × E → T))
      (g := fun t : T => ξ t i)
      (x := (t₀, x₀))
      hi continuousAt_fst
  have hnorm (i : Fin N) :
      ContinuousAt (fun p : T × E => ‖p.2 - ξ p.1 i‖) (t₀, x₀) :=
    (continuousAt_snd.sub (hcoord i)).norm
  have hfar_event :
      ∀ᶠ p : T × E in 𝓝 (t₀, x₀),
        ∀ i : Fin N, r₀ < ‖p.2 - ξ p.1 i‖ := by
    refine Filter.eventually_all.mpr ?_
    intro i
    exact (hnorm i).tendsto.eventually (isOpen_Ioi.mem_nhds (hfar i))
  have hΩ_event :
      ∀ᶠ p : T × E in 𝓝 (t₀, x₀), p.2 ∈ Ω :=
    continuousAt_snd.tendsto.eventually (hΩ.mem_nhds hx)
  have hgood :
      {p : T × E | p.2 ∈ Ω ∧
        ∀ i : Fin N, r₀ < ‖p.2 - ξ p.1 i‖} ∈ 𝓝 (t₀, x₀) :=
    hΩ_event.and hfar_event
  obtain ⟨S, hS, W, hW, hSW⟩ := mem_nhds_prod_iff.mp hgood
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.mp hW
  have hball : ball x₀ (2 * (δ / 4)) ⊆ W := by
    intro x hxball
    apply hδW
    have hdist : dist x x₀ < 2 * (δ / 4) := mem_ball.mp hxball
    exact mem_ball.mpr (by linarith)
  refine ⟨δ / 4, by linarith, S, hS, ?_, ?_⟩
  · intro x hxball
    exact (hSW (show (t₀, x) ∈ S ×ˢ W from
      ⟨mem_of_mem_nhds hS, hball hxball⟩)).1
  · intro t ht x hxball i
    exact (hSW (show (t, x) ∈ S ×ˢ W from
      ⟨ht, hball hxball⟩)).2 i

end RadialPower.ReducedC1
