import LinearActualCommonBubbleLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology
namespace RadialPower.LinearInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Compactness of the original configuration set supplies converging centers
while retaining every already-selected physical profile and its C1 limit. -/
theorem common_bubble_limits_with_center_convergence {N:ℕ}
    {p κ:ℕ→ℝ} {κ₀ M:ℝ} {ξ:ℕ→Fin N→E} {z:ℕ→Fin N→ℝ×ℝ}
    {u v:ℕ→E→ℝ} {K:Set (Fin N→E)} (hK:IsCompact K) (hξ:∀n,ξ n∈K)
    {φ:ℕ→ℕ} (hφ:StrictMono φ) {U V:Fin N→E→ℝ}
    (hlim:∀i,ActualBubbleLimitAt p κ κ₀ M ξ z u v i φ (U i) (V i)) :
    ∃ψ:ℕ→ℕ,StrictMono ψ ∧ StrictMono (φ∘ψ) ∧ ∃ξ₀:Fin N→E,ξ₀∈K ∧
      Tendsto (fun n=>ξ (φ (ψ n))) atTop (𝓝 ξ₀) ∧
      ∀i,ActualBubbleLimitAt p κ κ₀ M ξ z u v i (φ∘ψ) (U i) (V i) := by
  obtain ⟨ξ₀,hξ₀,ψ,hψ,hconv⟩:=hK.tendsto_subseq (fun n=>hξ (φ n))
  exact ⟨ψ,hψ,hφ.comp hψ,ξ₀,hξ₀,hconv,fun i=>(hlim i).subsequence ψ hψ⟩

end RadialPower.LinearInverse
