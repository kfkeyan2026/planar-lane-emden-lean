import FiniteExpansionParameterInterval

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set RadialShooting
noncomputable section

namespace RadialPower

theorem expansion_uniform_power_cutoff {k₀ δ : ℝ} (hk₀ : 0 < k₀) (hδ : 0 < δ)
    (l : ℝ) : ∃ P : ℝ, 0 < P ∧ ∀ p k s : ℝ,
      P ≤ p → k₀ ≤ k → l ≤ s →
      1 < p ∧ 1 < k*p ∧ 1/p ≤ δ ∧ 1/(k*p) ≤ δ ∧ -(k*p) < s := by
  let A := (2+|l|+1/δ)/k₀
  let P := 2+1/δ+A
  have hd : 0 < 1/δ := one_div_pos.mpr hδ
  have hA : 0 < A := by dsimp [A]; positivity
  have hP : 0 < P := by dsimp [P]; linarith
  refine ⟨P,hP,?_⟩
  intro p k s hp hk hs
  have hp1 : 1 < p := by dsimp [P] at hp; linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpd : 1/δ ≤ p := by dsimp [P] at hp; linarith
  have hpA : A ≤ p := by dsimp [P] at hp; linarith
  have hkp : k₀*p ≤ k*p := mul_le_mul_of_nonneg_right hk hp0.le
  have hprod : 2+|l|+1/δ ≤ p*k₀ := (div_le_iff₀ hk₀).mp hpA
  have hq1 : 1 < k*p := by nlinarith [abs_nonneg l]
  have hqd : 1/δ ≤ k*p := by nlinarith [abs_nonneg l]
  have hpinv : 1/p ≤ δ := by
    apply (div_le_iff₀ hp0).mpr
    have hh := (div_le_iff₀ hδ).mp hpd
    nlinarith
  have hqinv : 1/(k*p) ≤ δ := by
    apply (div_le_iff₀ (zero_lt_one.trans hq1)).mpr
    have hh := (div_le_iff₀ hδ).mp hqd
    nlinarith
  refine ⟨hp1,hq1,hpinv,hqinv,?_⟩
  nlinarith [neg_abs_le l,abs_nonneg l]

theorem expansion_uniform_rho_cutoff {k₀ δ : ℝ} (hk₀ : 0 < k₀) (hδ : 0 < δ) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ k : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → k₀ ≤ k →
      ρ ≤ δ ∧ ρ/k ≤ δ := by
  refine ⟨min δ (k₀*δ),lt_min hδ (mul_pos hk₀ hδ),?_⟩
  intro ρ k _hρ hρ₀ hk
  have hkpos : 0 < k := hk₀.trans_le hk
  refine ⟨hρ₀.trans (min_le_left _ _), (div_le_iff₀ hkpos).mpr ?_⟩
  have hbound := hρ₀.trans (min_le_right _ _)
  nlinarith [mul_le_mul_of_nonneg_right hk hδ.le]

end RadialPower

#print axioms RadialPower.expansion_uniform_power_cutoff
#print axioms RadialPower.expansion_uniform_rho_cutoff
