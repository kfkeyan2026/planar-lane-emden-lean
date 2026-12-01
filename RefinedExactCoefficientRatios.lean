import ReducedActualOuterCoefficientC1

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set
namespace RadialPower.ReducedEquations
open Matching ProjectionCell Geometric

/-- The exact finite-p Green coefficient, before replacement by its limit. -/
def exactOuterAlpha (p κ ell t : ℝ) (hp : 1 < p) (hq : 1 < κ*p) : ℝ :=
  p*(2*Real.pi*amplitudeU p (κ*p) (p*concentrationRate κ+ell)*
    massA (matchedProfile p κ t hp hq)/(κ*p))

/-- The second exact finite-p Green coefficient. -/
def exactOuterBeta (p κ ell t : ℝ) (hp : 1 < p) (hq : 1 < κ*p) : ℝ :=
  p*(2*Real.pi*amplitudeV p (κ*p) (p*concentrationRate κ+ell)*
    massB (matchedProfile p κ t hp hq)/p)

/-- All common logarithmic amplitude terms cancel literally. The masses
are those of the actual matched finite-power profiles. This identity holds
before any asymptotic estimate or use of the matching equations. -/
theorem exact_outer_coefficient_ratios (p κ ell₁ ell₂ t₁ t₂ : ℝ)
    (hp : 1 < p) (hq : 1 < κ*p) :
    exactOuterAlpha p κ ell₂ t₂ hp hq / exactOuterAlpha p κ ell₁ t₁ hp hq =
      Real.exp (exponentU p (κ*p)*(ell₂-ell₁)) *
        (massA (matchedProfile p κ t₂ hp hq) / massA (matchedProfile p κ t₁ hp hq)) ∧
    exactOuterBeta p κ ell₂ t₂ hp hq / exactOuterBeta p κ ell₁ t₁ hp hq =
      Real.exp (exponentV p (κ*p)*(ell₂-ell₁)) *
        (massB (matchedProfile p κ t₂ hp hq) / massB (matchedProfile p κ t₁ hp hq)) := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans hp)
  have hq0 : κ*p ≠ 0 := ne_of_gt (zero_lt_one.trans hq)
  have hcu : p*(2*Real.pi)/(κ*p) ≠ 0 := by positivity
  have hcv : 2*Real.pi ≠ 0 := by positivity
  have hU (ell t : ℝ) : exactOuterAlpha p κ ell t hp hq =
      (p*(2*Real.pi)/(κ*p)) *
        (amplitudeU p (κ*p) (p*concentrationRate κ+ell)*massA (matchedProfile p κ t hp hq)) := by
    unfold exactOuterAlpha; ring
  have hV (ell t : ℝ) : exactOuterBeta p κ ell t hp hq =
      (2*Real.pi) *
        (amplitudeV p (κ*p) (p*concentrationRate κ+ell)*massB (matchedProfile p κ t hp hq)) := by
    unfold exactOuterBeta
    field_simp
  have hr := actual_amplitude_ratios p (κ*p) (p*concentrationRate κ) ell₁ ell₂
  constructor
  · rw [hU, hU, mul_div_mul_left _ _ hcu, mul_div_mul_comm, hr.1]
  · rw [hV, hV, mul_div_mul_left _ _ hcv, mul_div_mul_comm, hr.2]

end RadialPower.ReducedEquations

namespace RadialPower.Matching

/-- Exact reciprocal-p errors of the two scaling exponents. -/
theorem scaling_exponent_first_order_identities {p κ : ℝ}
    (hp : 1 < p) (hq : 1 < κ*p) :
    exponentU p (κ*p) - 2/(κ*p) = exponentV p (κ*p)/(κ*p) ∧
    exponentV p (κ*p) - 2/p = exponentU p (κ*p)/p := by
  generalize hqe : κ*p = q at hq ⊢
  have hp0 := ne_of_gt (zero_lt_one.trans hp)
  have hq0 := ne_of_gt (zero_lt_one.trans hq)
  have hden : p*q-1 ≠ 0 := by
    have hprod := mul_pos (sub_pos.mpr hp) (sub_pos.mpr hq)
    nlinarith
  have hden' : q*p-1 ≠ 0 := by simpa only [mul_comm] using hden
  constructor <;> dsimp [exponentU, exponentV] <;> field_simp [hp0, hq0, hden, hden'] <;> ring

/-- The reciprocal-p scaling expansions have a common true p^-2 error
throughout the original compact kappa interval. -/
theorem scaling_exponents_uniform_second_order {k₀ k₁ : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) :
    ∃ P C : ℝ, 1 < P ∧ 0 < C ∧ ∀ p κ : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
      1 < p ∧ 1 < κ*p ∧
      |exponentU p (κ*p)-2/(κ*p)| ≤ C/p^2 ∧
      |exponentV p (κ*p)-2/p| ≤ C/p^2 := by
  obtain ⟨P,B,_hP,hB,hscale⟩ := scaling_exponents_uniform hk₀ hk
  let C := B+B/k₀
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨max 2 (max P (2/k₀)),C,
    (show (1:ℝ)<2 by norm_num).trans_le (le_max_left _ _),hC,?_⟩
  intro p κ hp hκ
  have hp2 : 2 ≤ p := (le_max_left _ _).trans hp
  have hp0 : 0 < p := by linarith
  have hκ0 : 0 < κ := hk₀.trans_le hκ.1
  have hpP : P ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hkp : 2 ≤ k₀*p := by
    have hh := (div_le_iff₀ hk₀).mp
      ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
    nlinarith
  have hq1 : 1 < κ*p := by nlinarith [mul_le_mul_of_nonneg_right hκ.1 hp0.le]
  have hp1 : 1 < p := by linarith
  obtain ⟨hu,hv,huB,hvB⟩ := hscale p κ hpP hκ
  obtain ⟨hU,hV⟩ := scaling_exponent_first_order_identities hp1 hq1
  have hBC : B ≤ C := le_add_of_nonneg_right (div_pos hB hk₀).le
  have hBCk : B/k₀ ≤ C := le_add_of_nonneg_left hB.le
  refine ⟨hp1,hq1,?_,?_⟩
  · rw [hU, abs_of_pos (div_pos hv (mul_pos hκ0 hp0))]
    calc
      _ ≤ (B/p)/(κ*p) := div_le_div_of_nonneg_right hvB (mul_pos hκ0 hp0).le
      _ ≤ (B/p)/(k₀*p) := div_le_div_of_nonneg_left (div_pos hB hp0).le
        (mul_pos hk₀ hp0) (mul_le_mul_of_nonneg_right hκ.1 hp0.le)
      _ = (B/k₀)/p^2 := by ring
      _ ≤ C/p^2 := div_le_div_of_nonneg_right hBCk (sq_nonneg p)
  · rw [hV, abs_of_pos (div_pos hu hp0)]
    calc
      _ ≤ (B/p)/p := div_le_div_of_nonneg_right huB hp0.le
      _ = B/p^2 := by ring
      _ ≤ C/p^2 := div_le_div_of_nonneg_right hBC (sq_nonneg p)

end RadialPower.Matching
