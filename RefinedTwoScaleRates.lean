import ReducedC1UniformLogRate

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000

noncomputable section

namespace RadialPower.ReducedC1

open ProjectedLinear ProjectionCell ReducedEquations

theorem refined_two_scale_rates {k₀ k₁ m η A₀ A₁ : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m) (hη : 0 < η)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) :
    ∃ P C : ℝ, 1 < P ∧ 0 < C ∧ ∀ p κ : ℝ, P ≤ p → κ∈Set.Icc k₀ k₁ →
      let ε := Real.exp (-(p*concentrationRate κ))
      0 ≤ ε^(m-2)+p*ε^η ∧
      ε^(m-2)+p*ε^η ≤ ε^(m-2)+p^2*ε^η ∧
      ε^(m-2)+p^2*ε^η ≤ C/p^2 ∧
      A₀*(ε^(m-2)+p*ε^η) ≤ 1 ∧
      A₁*(ε^(m-2)+p^2*ε^η) ≤ 1 := by
  let lam0 := k₀ / (2 * (1 + k₁))
  have hlam0 : 0 < lam0 :=
    (concentrationRate_compact_bounds hk₀
      (show k₀ ∈ Set.Icc k₀ k₁ from ⟨le_rfl, hk⟩)).1
  let b := 1 / (lam0 * ((m - 2) / 2))
  let d := 1 / (lam0 * (η / 4))
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have hd : 0 < d := by
    dsimp [d]
    positivity
  let C := b^2 + d^4
  have hC : 0 < C := by
    dsimp [C]
    positivity
  let P := max 2 (max (A₀ * C + 1) (A₁ * C + 1))
  have hP2 : (2 : ℝ) ≤ P := le_max_left _ _
  have hP₀ : A₀ * C + 1 ≤ P :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hP₁ : A₁ * C + 1 ≤ P :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨P, C, by linarith, hC, ?_⟩
  intro p κ hp hκ
  have hp2 : 2 ≤ p := hP2.trans hp
  have hp0 : 0 < p := by linarith
  have hpsq : 0 < p^2 := by positivity
  have hp₀ : A₀ * C + 1 ≤ p := hP₀.trans hp
  have hp₁ : A₁ * C + 1 ≤ p := hP₁.trans hp
  have hlam : lam0 ≤ concentrationRate κ :=
    (concentrationRate_compact_bounds hk₀ hκ).2.1
  let ε := Real.exp (-(p * concentrationRate κ))
  have he : 0 < ε := Real.exp_pos _
  have hhalf := exponential_power_inverse_bound hp0 hlam0 hlam
    (show 0 < (m - 2) / 2 by linarith)
  have hquarter := exponential_power_inverse_bound hp0 hlam0 hlam
    (show 0 < η / 4 by positivity)
  change ε^((m - 2) / 2) ≤ b / p at hhalf
  change ε^(η / 4) ≤ d / p at hquarter
  have hsplit₂ : ε^(m - 2) = (ε^((m - 2) / 2))^2 := by
    rw [pow_two, ← Real.rpow_add he]
    congr 1
    ring
  have hsplit₄ : ε^η = (ε^(η / 4))^4 := by
    rw [pow_succ, pow_succ, pow_two,
      ← Real.rpow_add he, ← Real.rpow_add he, ← Real.rpow_add he]
    congr 1
    ring
  have htail : ε^(m - 2) ≤ b^2 / p^2 := by
    calc
      ε^(m - 2) = (ε^((m - 2) / 2))^2 := hsplit₂
      _ ≤ (b / p)^2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg he.le _) hhalf 2
      _ = b^2 / p^2 := by ring
  have hcore : p^2 * ε^η ≤ d^4 / p^2 := by
    calc
      p^2 * ε^η = p^2 * (ε^(η / 4))^4 := by rw [hsplit₄]
      _ ≤ p^2 * (d / p)^4 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.rpow_nonneg he.le _) hquarter 4)
          (sq_nonneg p)
      _ = d^4 / p^2 := by
        field_simp
  have hscale : ε^(m - 2) + p * ε^η ≤ ε^(m - 2) + p^2 * ε^η := by
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg he.le η)
    nlinarith
  have hbound : ε^(m - 2) + p^2 * ε^η ≤ C / p^2 := by
    calc
      _ ≤ b^2 / p^2 + d^4 / p^2 := add_le_add htail hcore
      _ = C / p^2 := by
        dsimp [C]
        ring
  have hnorm₀ : A₀ * (C / p^2) ≤ 1 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hpsq).mpr
    nlinarith [sq_nonneg (p - 1)]
  have hnorm₁ : A₁ * (C / p^2) ≤ 1 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hpsq).mpr
    nlinarith [sq_nonneg (p - 1)]
  change 0 ≤ ε^(m - 2) + p * ε^η ∧
    ε^(m - 2) + p * ε^η ≤ ε^(m - 2) + p^2 * ε^η ∧
    ε^(m - 2) + p^2 * ε^η ≤ C / p^2 ∧
    A₀ * (ε^(m - 2) + p * ε^η) ≤ 1 ∧
    A₁ * (ε^(m - 2) + p^2 * ε^η) ≤ 1
  refine ⟨by positivity, hscale, hbound, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (hscale.trans hbound) hA₀).trans hnorm₀
  · exact (mul_le_mul_of_nonneg_left hbound hA₁).trans hnorm₁

end RadialPower.ReducedC1
