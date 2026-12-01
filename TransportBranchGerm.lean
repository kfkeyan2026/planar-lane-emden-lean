import MatchingConfiguration

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter
open scoped Topology
namespace RadialPower.Matching
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Independently constructed canonical matching branches agree on their
common neighborhood by the original matching tube uniqueness. -/
theorem matching_branch_eventuallyEq {n : ℕ} {p κ : ℝ}
    {R : Plane → ℝ} {G : Plane → Plane → ℝ}
    {U₁ U₂ : Set (Fin n → Plane)} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {z₁ z₂ : (Fin n → Plane) → Fin n → ℝ×ℝ}
    (hz₁ : ∀ ξ ∈ U₁,∀ y : Fin n → ℝ×ℝ,
      ‖y-leadingConfiguration κ R G ξ‖ ≤ 1 → matchingSystem p κ R G ξ y = 0 → y=z₁ ξ)
    (hz₂ : ∀ ξ ∈ U₂,matchingSystem p κ R G ξ (z₂ ξ)=0 ∧
      ‖z₂ ξ-leadingConfiguration κ R G ξ‖ ≤ 1)
    {ξ : Fin n → Plane} (hξ₁ : ξ ∈ U₁) (hξ₂ : ξ ∈ U₂) :
    z₁ =ᶠ[𝓝 ξ] z₂ := by
  filter_upwards [(hU₁.inter hU₂).mem_nhds ⟨hξ₁,hξ₂⟩] with η hη
  exact (hz₁ η hη.1 (z₂ η) (hz₂ η hη.2).2 (hz₂ η hη.2).1).symm

/-- Every literal quantity built from equal branch germs has the same
transport derivative. This lets independently proved clauses use a single
canonical branch in the final manuscript statement. -/
theorem branch_germ_transport_deriv_eq {n : ℕ}
    {z₁ z₂ : (Fin n → Plane) → Fin n → ℝ×ℝ} {ξ : Fin n → Plane}
    (hz : z₁ =ᶠ[𝓝 ξ] z₂) (v : Fin n → Plane)
    (F : ℝ → (Fin n → Plane) → (Fin n → ℝ×ℝ) → ℝ) :
    deriv (fun t : ℝ => F t (ξ+t • v) (z₁ (ξ+t • v))) 0 =
      deriv (fun t : ℝ => F t (ξ+t • v) (z₂ (ξ+t • v))) 0 := by
  have hc : Continuous (fun t : ℝ => ξ+t • v) := by fun_prop
  have ht : Tendsto (fun t : ℝ => ξ+t • v) (𝓝 0) (𝓝 ξ) := by
    simpa only [zero_smul,add_zero] using hc.continuousAt.tendsto (x := (0:ℝ))
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hz.comp_tendsto ht] with t h
  simp only [Function.comp_apply] at h
  rw [h]

end RadialPower.Matching
