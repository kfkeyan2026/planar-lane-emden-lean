import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace RadialPower.ReducedEquations

open Set Filter
open scoped Topology

theorem uniform_closed_C1_along_selected_centers
    {T X E : Type*} [TopologicalSpace T] [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (u v : T × X → E → ℝ) (z : T → X) (hz : Continuous z)
    (hC1 : ∀ s₀ : T × X, ∀ ε > 0, ∀ᶠ s in 𝓝 s₀, ∀ x ∈ S,
      |u s x - u s₀ x| +
      ‖fderivWithin ℝ (u s) S x - fderivWithin ℝ (u s₀) S x‖ +
      (|v s x - v s₀ x| +
       ‖fderivWithin ℝ (v s) S x - fderivWithin ℝ (v s₀) S x‖) < ε) :
    ∀ t₀ : T, ∀ ε > 0, ∀ᶠ t in 𝓝 t₀, ∀ x ∈ S,
      |u (t, z t) x - u (t₀, z t₀) x| +
      ‖fderivWithin ℝ (u (t, z t)) S x -
        fderivWithin ℝ (u (t₀, z t₀)) S x‖ +
      (|v (t, z t) x - v (t₀, z t₀) x| +
       ‖fderivWithin ℝ (v (t, z t)) S x -
         fderivWithin ℝ (v (t₀, z t₀)) S x‖) < ε := by
  intro t₀ ε hε
  exact (continuous_id.prodMk hz).continuousAt.tendsto.eventually
    (hC1 (t₀, z t₀) ε hε)

end RadialPower.ReducedEquations
