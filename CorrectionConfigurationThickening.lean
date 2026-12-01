import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace RadialPower.TransportCorrection

open Set Metric

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem configuration_cthickening_geometry {n : ℕ} {Ω : Set Plane}
    {K : Set (Fin n → Plane)} (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4 * ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i ≠ j →
      Disjoint (ball (ξ i) (4 * ρ)) (ball (ξ j) (4 * ρ))) :
    let K' := cthickening (ρ / 16) K
    let r := 15 * ρ / 16
    IsCompact K' ∧ K ⊆ interior K' ∧ 0 < r ∧
      (∀ ξ ∈ K', ∀ i, ball (ξ i) (4 * r) ⊆ Ω) ∧
      (∀ ξ ∈ K', ∀ i j, i ≠ j →
        Disjoint (ball (ξ i) (4 * r)) (ball (ξ j) (4 * r))) := by
  dsimp only
  have hsmall : 0 < ρ / 16 := by linarith
  have hlarge : 0 < ρ / 8 := by linarith
  have hlt : ρ / 16 < ρ / 8 := by linarith
  have hwitness :
      ∀ ξ ∈ cthickening (ρ / 16) K,
        ∃ ξ₀ ∈ K, ∀ i,
          ball (ξ i) (4 * (15 * ρ / 16)) ⊆ ball (ξ₀ i) (4 * ρ) := by
    intro ξ hξ
    have ht : ξ ∈ thickening (ρ / 8) K :=
      (Metric.cthickening_subset_thickening' hlarge hlt K) hξ
    rcases Metric.mem_thickening_iff.mp ht with ⟨ξ₀, hξ₀, hdist⟩
    refine ⟨ξ₀, hξ₀, ?_⟩
    intro i x hx
    have hx_dist : dist x (ξ i) < 4 * (15 * ρ / 16) :=
      Metric.mem_ball.mp hx
    have hi_dist : dist (ξ i) (ξ₀ i) < ρ / 8 :=
      lt_of_le_of_lt (dist_le_pi_dist ξ ξ₀ i) hdist
    apply Metric.mem_ball.mpr
    have htriangle := dist_triangle x (ξ i) (ξ₀ i)
    linarith
  refine ⟨hK.cthickening, ?_, ?_, ?_, ?_⟩
  · exact (Metric.self_subset_thickening hsmall K).trans
      (Metric.thickening_subset_interior_cthickening (ρ / 16) K)
  · linarith
  · intro ξ hξ i
    rcases hwitness ξ hξ with ⟨ξ₀, hξ₀, hballs⟩
    exact (hballs i).trans (hinside ξ₀ hξ₀ i)
  · intro ξ hξ i j hij
    rcases hwitness ξ hξ with ⟨ξ₀, hξ₀, hballs⟩
    exact (hsep ξ₀ hξ₀ i j hij).mono (hballs i) (hballs j)

end RadialPower.TransportCorrection
