import FiniteExpansionParameterInterval

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set Filter RadialShooting
open scoped Topology

noncomputable section

namespace RadialPower

theorem ExpansionParameterInterval.uniform_shift {k₀ k₁ m l u T : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hT : 0 ≤ T) :
    ∃ P : ℝ, 0 < P ∧ ∀ p κ t : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ → |t| ≤ T →
      massRatioParameter globalSolution κ + t/p ∈ Icc l u := by
  let a : ℝ := massRatioParameter globalSolution k₁
  let b : ℝ := massRatioParameter globalSolution k₀
  have ha : l < a :=
    (hJ.contains k₁ ⟨hk, le_rfl⟩).1
  have hb : b < u :=
    (hJ.contains k₀ ⟨le_rfl, hk⟩).2
  let η : ℝ := min (a - l) (u - b)
  have hη : 0 < η := by
    exact lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  have hηa : η ≤ a - l := min_le_left _ _
  have hηb : η ≤ u - b := min_le_right _ _
  let P : ℝ := 1 + T / η
  have hP : 0 < P := by
    have hnonneg : 0 ≤ T / η := div_nonneg hT (le_of_lt hη)
    dsimp [P]
    linarith
  refine ⟨P, hP, ?_⟩
  intro p κ t hp hκ ht
  have hpp : 0 < p := lt_of_lt_of_le hP hp
  have hκpos : 0 < κ := lt_of_lt_of_le hk₀ hκ.1
  have hk₁pos : 0 < k₁ := lt_of_lt_of_le hk₀ hk
  have hantitone :=
    (massRatioParameter_strictAnti globalSolution).antitoneOn
  have has : a ≤ massRatioParameter globalSolution κ := by
    exact hantitone
      (show κ ∈ Ioi 0 from hκpos)
      (show k₁ ∈ Ioi 0 from hk₁pos)
      hκ.2
  have hsb : massRatioParameter globalSolution κ ≤ b := by
    exact hantitone
      (show k₀ ∈ Ioi 0 from hk₀)
      (show κ ∈ Ioi 0 from hκpos)
      hκ.1
  have hdiv : T / η ≤ p := by
    dsimp [P] at hp
    linarith
  have hTp : T ≤ η * p := by
    have hmul : T ≤ p * η := (div_le_iff₀ hη).mp hdiv
    simpa [mul_comm] using hmul
  have htlo : -T ≤ t := (abs_le.mp ht).1
  have hthi : t ≤ T := (abs_le.mp ht).2
  have hshiftlo : -η ≤ t / p := by
    apply (le_div_iff₀ hpp).2
    nlinarith
  have hshifthi : t / p ≤ η := by
    apply (div_le_iff₀ hpp).2
    nlinarith
  constructor
  · linarith
  · linarith

end RadialPower

#print axioms RadialPower.ExpansionParameterInterval.uniform_shift
