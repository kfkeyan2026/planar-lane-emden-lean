import FiniteExpansionArgumentJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem polynomial_exp_bounded_on_lower_halfline (M : ℕ) (C₀ : ℝ)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ≤ C₀, (1+|z|^M)*Real.exp (ζ*z) ≤ B := by
  let A : ℝ := (M.factorial:ℝ)/ζ^M
  let D : ℝ := (1+(max C₀ 0)^M)*Real.exp (ζ*max C₀ 0)
  have hA : 0 < A := div_pos (by positivity) (pow_pos hζ M)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨1+A+D,by positivity,?_⟩
  intro z hz
  by_cases hz0 : z ≤ 0
  · have ha := Real.pow_div_factorial_le_exp (ζ*|z|) (mul_nonneg hζ.le (abs_nonneg z)) M
    have ha' : (ζ*|z|)^M ≤ Real.exp (ζ*|z|)*(M.factorial:ℝ) :=
      (div_le_iff₀ (by positivity : (0:ℝ) < M.factorial)).mp ha
    rw [mul_pow] at ha'
    have hp : |z|^M ≤ A*Real.exp (-(ζ*z)) := by
      calc
        _ = (ζ^M*|z|^M)/ζ^M := by field_simp
        _ ≤ (Real.exp (ζ*|z|)*(M.factorial:ℝ))/ζ^M :=
          div_le_div_of_nonneg_right ha' (pow_pos hζ M).le
        _ = _ := by rw [abs_of_nonpos hz0,mul_neg]; dsimp [A]; ring
    have he : Real.exp (ζ*z) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hζ.le hz0)
    have hh := mul_le_mul_of_nonneg_right hp (Real.exp_pos (ζ*z)).le
    have hcancel : (A*Real.exp (-(ζ*z)))*Real.exp (ζ*z)=A := by
      rw [mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
    rw [hcancel] at hh
    nlinarith
  · have hzpos : 0 ≤ z := (lt_of_not_ge hz0).le
    have hzmax : |z| ≤ max C₀ 0 := by rw [abs_of_nonneg hzpos]; exact hz.trans (le_max_left _ _)
    have hh : (1+|z|^M)*Real.exp (ζ*z) ≤ D := by
      dsimp [D]
      gcongr
      exact hz.trans (le_max_left _ _)
    linarith

/-- Uniform exponential loss for the literal argument derivatives,
including every point on and past the positive-part threshold. -/
theorem parameterPower_argument_exponential_envelope (N : ℕ) (C₀ : ℝ)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ ρ₀ D : ℝ, 0 < ρ₀ ∧ 0 < D ∧ (N:ℝ)*ρ₀ < 1 ∧
      ∀ n ≤ N, ∀ ρ z : ℝ, 0 < ρ → ρ ≤ ρ₀ → z ≤ C₀ →
      |iteratedDeriv n (parameterPower ρ) z| ≤ D*Real.exp (α*z) := by
  let ζ := (1-α)/2
  have hζ : 0 < ζ := by dsimp [ζ]; linarith
  have hζ1 : ζ < 1 := by dsimp [ζ]; linarith
  obtain ⟨ρ₀,C,hρ₀,hC,hN,hbound⟩ := parameterPower_argument_full_uniform_bound N C₀ ζ hζ hζ1
  obtain ⟨B,hB,hpoly⟩ := polynomial_exp_bounded_on_lower_halfline (parameterPowerPolynomialOrder N) C₀ hζ
  refine ⟨ρ₀,C*B,hρ₀,mul_pos hC hB,hN,?_⟩
  intro n hn ρ z hρ hρmax hz
  calc
    _ ≤ C*(1+|z|^(parameterPowerPolynomialOrder N))*Real.exp ((1-ζ)*z) :=
      hbound n hn ρ z hρ hρmax hz
    _ = C*((1+|z|^(parameterPowerPolynomialOrder N))*Real.exp (ζ*z))*Real.exp (α*z) := by
      have he : Real.exp ((1-ζ)*z)=Real.exp (ζ*z)*Real.exp (α*z) := by
        rw [←Real.exp_add]
        congr 1
        dsimp [ζ]
        ring
      rw [he]
      ring
    _ ≤ C*B*Real.exp (α*z) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpoly z hz) hC.le)
        (Real.exp_pos _).le

end RadialPower

#print axioms RadialPower.polynomial_exp_bounded_on_lower_halfline
#print axioms RadialPower.parameterPower_argument_exponential_envelope
