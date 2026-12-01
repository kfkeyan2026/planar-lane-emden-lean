import MatchingConfigurationDomain

set_option autoImplicit false
noncomputable section
open Set Metric
namespace RadialPower.Geometric
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A single positive radius works on the whole compact family of admissible
configurations, including the empty family and zero-center case. -/
theorem compact_configuration_radius {n : ℕ} {Ω : Set Plane} (hΩ : IsOpen Ω)
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hsub : K ⊆ Matching.admissibleConfigurations n Ω) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ ξ ∈ K, ∀ i, ball (ξ i) (4 * ρ) ⊆ Ω) ∧
      (∀ ξ ∈ K, ∀ i j, i ≠ j →
        Disjoint (ball (ξ i) (4 * ρ)) (ball (ξ j) (4 * ρ))) := by
  classical
  obtain ⟨δ, hδ, hth⟩ := hK.exists_thickening_subset_open
    (Matching.admissibleConfigurations_isOpen hΩ) hsub
  refine ⟨δ / 8, by positivity, ?_, ?_⟩
  · intro ξ hξ i x hx
    let η : Fin n → Plane := Function.update ξ i x
    have hη : η ∈ Matching.admissibleConfigurations n Ω := by
      apply hth
      refine mem_thickening_iff.mpr ⟨ξ, hξ, (dist_pi_lt_iff hδ).mpr ?_⟩
      intro k
      by_cases hki : k = i
      · subst k
        simpa [η] using (lt_of_lt_of_le hx (by linarith : 4 * (δ / 8) ≤ δ))
      · simpa [η, Function.update_of_ne hki] using hδ
    simpa [η] using hη.1 i
  · intro ξ hξ i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    let η : Fin n → Plane := fun k => if k = i ∨ k = j then x else ξ k
    have hη : η ∈ Matching.admissibleConfigurations n Ω := by
      apply hth
      refine mem_thickening_iff.mpr ⟨ξ, hξ, (dist_pi_lt_iff hδ).mpr ?_⟩
      intro k
      by_cases hki : k = i
      · subst k
        simpa [η] using (lt_of_lt_of_le hxi (by linarith : 4 * (δ / 8) ≤ δ))
      · by_cases hkj : k = j
        · subst k
          simpa [η] using (lt_of_lt_of_le hxj (by linarith : 4 * (δ / 8) ≤ δ))
        · simpa [η, hki, hkj] using hδ
    exact hη.2 i j hij (by simp [η])

end RadialPower.Geometric
