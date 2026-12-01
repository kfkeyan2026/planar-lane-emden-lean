import MatchingSystem
import Mathlib

set_option autoImplicit false

noncomputable section

namespace RadialPower.Matching

open Set Filter
open scoped Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem canonical_matching_branches_eventuallyEq
    {n : ℕ} {p κ : ℝ}
    {R : Plane → ℝ} {G : Plane → Plane → ℝ}
    {U V : Set (Fin n → Plane)}
    (hU : IsOpen U) (hV : IsOpen V)
    {ξ : Fin n → Plane} (hξU : ξ ∈ U) (hξV : ξ ∈ V)
    (z w : (Fin n → Plane) → Fin n → ℝ × ℝ)
    (hunique : ∀ η ∈ U, ∀ y,
      ‖y - leadingConfiguration κ R G η‖ ≤ 1 →
      matchingSystem p κ R G η y = 0 →
      y = z η)
    (hw : ∀ η ∈ V,
      ‖w η - leadingConfiguration κ R G η‖ ≤ 1 ∧
      matchingSystem p κ R G η (w η) = 0) :
    w =ᶠ[𝓝 ξ] z := by
  filter_upwards [hU.mem_nhds hξU, hV.mem_nhds hξV] with η hηU hηV
  exact hunique η hηU (w η) (hw η hηV).1 (hw η hηV).2

theorem matching_transport_germ
    {n : ℕ} {ξ v : Fin n → Plane}
    {z w : (Fin n → Plane) → Fin n → ℝ × ℝ}
    (he : w =ᶠ[𝓝 ξ] z)
    (F : ℝ → (Fin n → Plane) → (Fin n → ℝ × ℝ) → ℝ) :
    (fun t : ℝ => F t (ξ + t • v) (w (ξ + t • v))) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => F t (ξ + t • v) (z (ξ + t • v))) := by
  have hc : Continuous (fun t : ℝ => ξ + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto (fun t : ℝ => ξ + t • v) (𝓝 (0 : ℝ)) (𝓝 ξ) := by
    have hc0 : ContinuousAt (fun t : ℝ => ξ + t • v) (0 : ℝ) :=
      hc.continuousAt
    simpa only [zero_smul, add_zero] using hc0.tendsto
  have hp : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), w (ξ + t • v) = z (ξ + t • v) :=
    ht.eventually he
  filter_upwards [hp] with t ht
  rw [ht]

theorem matching_transport_hasDerivAt_iff
    {n : ℕ} {ξ v : Fin n → Plane}
    {z w : (Fin n → Plane) → Fin n → ℝ × ℝ}
    (he : w =ᶠ[𝓝 ξ] z)
    (F : ℝ → (Fin n → Plane) → (Fin n → ℝ × ℝ) → ℝ)
    {d : ℝ} :
    HasDerivAt (fun t : ℝ => F t (ξ + t • v) (w (ξ + t • v))) d 0 ↔
      HasDerivAt (fun t : ℝ => F t (ξ + t • v) (z (ξ + t • v))) d 0 := by
  exact (matching_transport_germ he F).hasDerivAt_iff

end RadialPower.Matching
