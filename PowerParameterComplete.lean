import PowerFarUniform
import PowerParameterContinuity
import PowerParameterMergeArithmetic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- This exponent depends on N alone, not on the upper spatial bound,
the requested exponential loss, or the selected parameter cutoff. -/
def parameterPowerPolynomialOrder (N : ℕ) : ℕ :=
  max (N*(2*N+1)) (3*N^2+N)

theorem parameterPower_full_uniform_bound (N : ℕ) (C₀ ζ : ℝ)
    (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 0 < C ∧ (N:ℝ)*ρ₀ < 1 ∧
      ∀ n ≤ N, ∀ ρ z : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → z ≤ C₀ →
      ‖iteratedFDerivWithin ℝ n (fun p : ℝ×ℝ => parameterPower p.1 p.2)
        {p | 0 ≤ p.1} (ρ,z)‖ ≤
      C*(1+|z|^(parameterPowerPolynomialOrder N))*Real.exp ((1-ζ)*z) := by
  obtain ⟨R,A,hR,hA,hnear⟩ := parameterPower_near_uniform_bound N C₀ ζ hζ.le
  obtain ⟨B,hB,hfar⟩ := parameterPower_far_uniform_bound N
  obtain ⟨ρ₀,hr,hρR,hρ1,hN,hsmall⟩ := exists_power_parameter_cutoff N hR hζ
  let C : ℝ := 2*max A B
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨ρ₀,C,hr,hC,hN,?_⟩
  intro n hn ρ z hρ hρmax hz
  have hMnear := one_add_abs_pow_le_larger (N*(2*N+1)) (parameterPowerPolynomialOrder N)
    (le_max_left _ _) z
  have hMfar := one_add_abs_pow_le_larger (3*N^2+N) (parameterPowerPolynomialOrder N)
    (le_max_right _ _) z
  by_cases ht : -1/2 ≤ ρ*z
  · calc
      _ ≤ A*(1+|z|^(N*(2*N+1)))*Real.exp ((1-ζ)*z) :=
        hnear n hn ρ z hρ (hρmax.trans hρR) hz ht
      _ ≤ (max A B)*(2*(1+|z|^(parameterPowerPolynomialOrder N)))*Real.exp ((1-ζ)*z) := by
        gcongr
        exact le_max_left A B
      _ = C*(1+|z|^(parameterPowerPolynomialOrder N))*Real.exp ((1-ζ)*z) := by
        dsimp [C]; ring
  · have ht' : ρ*z < -1/2 := lt_of_not_ge ht
    have hρpos : 0 < ρ := lt_of_le_of_ne hρ (by
      intro he
      have : ρ=0 := he.symm
      norm_num [this] at ht')
    have hsmall' : ((N*(N+1):ℕ):ℝ)*ρ ≤ ζ :=
      (mul_le_mul_of_nonneg_left hρmax (Nat.cast_nonneg _)).trans hsmall
    have horder : (N:ℝ) < 1/ρ := (lt_div_iff₀ hρpos).mpr
      ((mul_le_mul_of_nonneg_left hρmax (Nat.cast_nonneg N)).trans_lt hN)
    calc
      _ ≤ B*(1+|z|^(3*N^2+N))*Real.exp ((1-ζ)*z) :=
        hfar n hn ρ z ζ hρpos (hρmax.trans hρ1) hζ1.le hsmall' horder (by linarith)
      _ ≤ (max A B)*(2*(1+|z|^(parameterPowerPolynomialOrder N)))*Real.exp ((1-ζ)*z) := by
        gcongr
        exact le_max_right A B
      _ = C*(1+|z|^(parameterPowerPolynomialOrder N))*Real.exp ((1-ζ)*z) := by
        dsimp [C]; ring

/-- Full Lemma 2.11. All jets are the literal within-set Frechet
derivatives on the parameter half-plane. Their coordinate evaluations
are mixed rho/z derivatives, with right parameter derivatives at zero. -/
theorem manuscript_power_parameters (N : ℕ) (C₀ ζ : ℝ)
    (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 0 < C ∧
      (∀ p : ℝ×ℝ, 0 ≤ p.1 → p.1 ≤ ρ₀ → p.2 ≤ C₀ →
        ContDiffWithinAt ℝ N (fun q : ℝ×ℝ => parameterPower q.1 q.2)
          {q | 0 ≤ q.1} p) ∧
      (∀ n ≤ N, ContinuousOn
        (iteratedFDerivWithin ℝ n (fun q : ℝ×ℝ => parameterPower q.1 q.2)
          {q | 0 ≤ q.1})
        {p : ℝ×ℝ | 0 ≤ p.1 ∧ p.1 ≤ ρ₀ ∧ p.2 ≤ C₀}) ∧
      (∀ j l : ℕ, j+l ≤ N →
        ContinuousOn (parameterPowerMixedJet j l)
          {p : ℝ×ℝ | 0 ≤ p.1 ∧ p.1 ≤ ρ₀ ∧ p.2 ≤ C₀} ∧
        ∀ ρ z : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → z ≤ C₀ →
          |parameterPowerMixedJet j l (ρ,z)| ≤
            C*(1+|z|^(parameterPowerPolynomialOrder N))*Real.exp ((1-ζ)*z)) ∧
      (∀ z : ℝ, HasDerivWithinAt (fun ρ => parameterPower ρ z)
        (-Real.exp z*z^2/2) (Ici 0) 0) := by
  obtain ⟨ρ₀,C,hr,hC,hN,hbound⟩ := parameterPower_full_uniform_bound N C₀ ζ hζ hζ1
  refine ⟨ρ₀,C,hr,hC,?_,?_,?_,parameterPower_hasDerivWithinAt_zero⟩
  · intro p hp hpr _
    exact parameterPower_contDiffWithinAt N hp
      ((mul_le_mul_of_nonneg_left hpr (Nat.cast_nonneg N)).trans_lt hN)
  · intro n hn
    exact parameterPower_jets_continuousOn_strip N n ρ₀ C₀ hn hN
  · intro j l hjl
    refine ⟨parameterPowerMixedJet_continuousOn_strip N j l ρ₀ C₀ hjl hN,?_⟩
    intro ρ z hρ hρr hz
    exact (parameterPowerMixedJet_norm_le j l (ρ,z)).trans (hbound (j+l) hjl ρ z hρ hρr hz)

end RadialPower

#print axioms RadialPower.parameterPower_full_uniform_bound
#print axioms RadialPower.manuscript_power_parameters
