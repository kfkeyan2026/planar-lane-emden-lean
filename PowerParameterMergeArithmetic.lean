import PowerNearUniform

set_option autoImplicit false
open Set
noncomputable section

namespace RadialPower

theorem one_add_abs_pow_le_larger (m M : ℕ) (hm : m ≤ M) (z : ℝ) :
    1+|z|^m ≤ 2*(1+|z|^M) := by
  by_cases hz : |z| ≤ 1
  · have hp : |z|^m ≤ 1 := pow_le_one₀ (abs_nonneg z) hz
    have hM : 0 ≤ |z|^M := pow_nonneg (abs_nonneg z) M
    linarith
  · have hp : |z|^m ≤ |z|^M := pow_le_pow_right₀ (le_of_not_ge hz) hm
    have hM : 0 ≤ |z|^M := pow_nonneg (abs_nonneg z) M
    linarith

/-- A single positive cutoff meeting the smoothness and both regional
estimate requirements. No constants depend on rho or z. -/
theorem exists_power_parameter_cutoff (N : ℕ) {R ζ : ℝ}
    (hR : 0 < R) (hζ : 0 < ζ) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ R ∧ ρ₀ ≤ 1 ∧
      (N:ℝ)*ρ₀ < 1 ∧ ((N*(N+1):ℕ):ℝ)*ρ₀ ≤ ζ := by
  let A : ℝ := 1/(2*((N:ℝ)+1))
  let B : ℝ := ζ/(((N*(N+1):ℕ):ℝ)+1)
  let ρ₀ : ℝ := min R (min 1 (min A B))
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hr : 0 < ρ₀ := lt_min hR (lt_min zero_lt_one (lt_min hA hB))
  have hR' : ρ₀ ≤ R := min_le_left _ _
  have h1 : ρ₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hAB : ρ₀ ≤ min A B := (min_le_right _ _).trans (min_le_right _ _)
  have hρA : ρ₀ ≤ A := hAB.trans (min_le_left _ _)
  have hρB : ρ₀ ≤ B := hAB.trans (min_le_right _ _)
  have ha : ρ₀*(2*((N:ℝ)+1)) ≤ 1 :=
    (le_div_iff₀ (by positivity : (0:ℝ)<2*((N:ℝ)+1))).mp hρA
  have hb : ρ₀*(((N*(N+1):ℕ):ℝ)+1) ≤ ζ :=
    (le_div_iff₀ (by positivity : (0:ℝ)<((N*(N+1):ℕ):ℝ)+1)).mp hρB
  exact ⟨ρ₀,hr,hR',h1,by nlinarith,by nlinarith⟩

end RadialPower

#print axioms RadialPower.one_add_abs_pow_le_larger
#print axioms RadialPower.exists_power_parameter_cutoff
