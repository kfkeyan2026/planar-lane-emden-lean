import FiniteExpansionSquareJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set
open scoped ContDiff
noncomputable section

namespace RadialPower

theorem squaredParameterSource_uniform_jet_bound (N : ℕ) (C₀ ζ : ℝ)
    (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ δ ≤ 1 ∧ (N:ℝ)*δ^2 < 1 ∧
      ∀ n ≤ N, ∀ t z : ℝ, |t| ≤ δ → z ≤ C₀ →
        ‖iteratedFDeriv ℝ n squaredParameterSource (t,z)‖ ≤
          C*(1+|z|^(parameterPowerPolynomialOrder N))*Real.exp ((1-ζ)*z) := by
  obtain ⟨ρ₀,A,hρ₀,hA,hN,hjet⟩ := parameterPower_full_uniform_bound N C₀ ζ hζ hζ1
  let δ := min 1 ρ₀
  have hδ : 0 < δ := lt_min zero_lt_one hρ₀
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδρ : δ ≤ ρ₀ := min_le_right _ _
  have hδself : δ^2 ≤ δ := by
    nlinarith only [mul_le_mul_of_nonneg_left hδ1 hδ.le]
  have hδsq : δ^2 ≤ ρ₀ := hδself.trans hδρ
  have hNδ : (N:ℝ)*δ^2 < 1 :=
    (mul_le_mul_of_nonneg_left hδsq (Nat.cast_nonneg _)).trans_lt hN
  let C : ℝ := N.factorial*A*2^N
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨δ,C,hδ,hC,hδ1,hNδ,?_⟩
  intro n hn t z ht hz
  have ht1 : |t| ≤ 1 := ht.trans hδ1
  have htself : |t|^2 ≤ |t| := by
    nlinarith only [mul_le_mul_of_nonneg_left ht1 (abs_nonneg t)]
  have htρ : t^2 ≤ ρ₀ := by
    rw [←sq_abs t]
    exact htself.trans (ht.trans hδρ)
  have hNt : (N:ℝ)*t^2 < 1 :=
    (mul_le_mul_of_nonneg_left htρ (Nat.cast_nonneg _)).trans_lt hN
  have hb := squaredParameterSource_composition_jet_bound (N := N) (n := n) (p := (t,z))
    (C := A*(1+|z|^(parameterPowerPolynomialOrder N))*Real.exp ((1-ζ)*z)) hn ht1 hNt
    (fun i hi => hjet i (hi.trans hn) (t^2) z (sq_nonneg _) htρ hz)
  have hfac : (n.factorial:ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hn
  have hpow : (2:ℝ)^n ≤ 2^N := pow_le_pow_right₀ (by norm_num) hn
  have henonneg : 0 ≤ A*(1+|z|^(parameterPowerPolynomialOrder N))*Real.exp ((1-ζ)*z) := by
    positivity
  calc
    _ ≤ n.factorial*(A*(1+|z|^(parameterPowerPolynomialOrder N))*Real.exp ((1-ζ)*z))*2^n := hb
    _ ≤ N.factorial*(A*(1+|z|^(parameterPowerPolynomialOrder N))*Real.exp ((1-ζ)*z))*2^N := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hfac henonneg) hpow
        (pow_nonneg (by norm_num) n) (mul_nonneg (Nat.cast_nonneg _) henonneg)
    _ = C*(1+|z|^(parameterPowerPolynomialOrder N))*Real.exp ((1-ζ)*z) := by
      dsimp [C]
      ring

end RadialPower

#print axioms RadialPower.squaredParameterSource_uniform_jet_bound
