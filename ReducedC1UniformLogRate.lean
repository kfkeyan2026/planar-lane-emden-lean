import LinearPhysicalTailDecomposition
import ReducedCanonicalOuterCoefficientBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
namespace RadialPower.ReducedC1
open ProjectedLinear ProjectionCell ReducedEquations

/-- Three reciprocal exponential bounds absorb the actual quadratic normalization. -/
theorem quadratic_exponential_power_reciprocal {p lam lam0 η : ℝ}
    (hp : 0 < p) (hlam0 : 0 < lam0) (hlam : lam0 ≤ lam) (hη : 0 < η) :
    p^2 * (Real.exp (-(p*lam)))^η ≤ (1/(lam0*(η/3)))^3/p := by
  let ε := Real.exp (-(p*lam))
  have he : 0 < ε := Real.exp_pos _
  have hh := exponential_power_inverse_bound hp hlam0 hlam
    (show 0 < η/3 by positivity)
  have hs : ε^η = (ε^(η/3))^3 := by
    rw [pow_succ, pow_two, ← Real.rpow_add he, ← Real.rpow_add he]
    congr 1
    ring
  change p^2 * ε^η ≤ _
  rw [hs]
  calc
    _ ≤ p^2 * ((1/(lam0*(η/3)))/p)^3 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.rpow_nonneg he.le _) hh 3) (sq_nonneg _)
    _ = _ := by field_simp

/-- The three errors occurring in the original moving-circle expansion. -/
def circleApproximationRate (p κ m η : ℝ) : ℝ :=
  (1+Real.log p)/p + p^2*(Real.exp (-(p*concentrationRate κ)))^η +
    (Real.exp (-(p*concentrationRate κ)))^(m-2)

/-- The original ratio interval supplies the positive rate. No exponential
smallness or target logarithmic estimate is assumed. -/
theorem circleApproximationRate_uniform_log {k₀ k₁ m η : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m) (hη : 0 < η) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
      1 ≤ Real.log p ∧ 0 ≤ circleApproximationRate p κ m η ∧
      circleApproximationRate p κ m η ≤ C*Real.log p/p := by
  let lam0 := k₀/(2*(1+k₁))
  have hl : 0 < lam0 := (concentrationRate_compact_bounds hk₀
    (show k₀ ∈ Icc k₀ k₁ from ⟨le_rfl,hk⟩)).1
  let A := (1/(lam0*(η/3)))^3
  let B := 1/(lam0*(m-2))
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨Real.exp 1, 2+A+B, Real.exp_pos _, by positivity, ?_⟩
  intro p κ hp hκ
  have hp0 : 0 < p := (Real.exp_pos 1).trans_le hp
  have hlog : 1 ≤ Real.log p := by
    simpa using Real.log_le_log (Real.exp_pos 1) hp
  have hlow := (concentrationRate_compact_bounds hk₀ hκ).2.1
  have ha := quadratic_exponential_power_reciprocal hp0 hl hlow hη
  have hb := exponential_power_inverse_bound hp0 hl hlow (sub_pos.mpr hm)
  change p^2*(Real.exp (-(p*concentrationRate κ)))^η ≤ A/p at ha
  change (Real.exp (-(p*concentrationRate κ)))^(m-2) ≤ B/p at hb
  refine ⟨hlog, by unfold circleApproximationRate; positivity, ?_⟩
  calc
    circleApproximationRate p κ m η ≤ (1+Real.log p)/p+A/p+B/p :=
      add_le_add (add_le_add_right ha _) hb
    _ ≤ (2+A+B)*Real.log p/p := by
      rw [← add_div, ← add_div]
      apply div_le_div_of_nonneg_right _ hp0.le
      nlinarith [mul_le_mul_of_nonneg_left hlog hA.le,
        mul_le_mul_of_nonneg_left hlog hB.le]

/-- The positive product of the actual canonical coefficients normalizes
any linear combination of the three errors, uniformly before p and kappa. -/
theorem normalized_circle_rate_uniform_log {k₀ k₁ m η A D : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m) (hη : 0 < η)
    (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
      0 < canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ ∧
      (A*circleApproximationRate p κ m η+D/p)/
        (canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ) ≤
        C*Real.log p/p := by
  obtain ⟨P,C,hP,hC,hr⟩ := circleApproximationRate_uniform_log hk₀ hk hm hη
  obtain ⟨B,b,_hB,hb,hcoef⟩ := canonical_outer_coefficients_uniform_bounds hk₀ hk
  refine ⟨P,(A*C+D)/b+1,hP,by positivity,?_⟩
  intro p κ hp hκ
  have hp0 := hP.trans_le hp
  obtain ⟨hl,hr0,hrate⟩ := hr p κ hp hκ
  have hprod := (hcoef κ hκ).2
  have hprod0 := hb.trans_le hprod
  refine ⟨hprod0,?_⟩
  have he : A*circleApproximationRate p κ m η+D/p ≤
      (A*C+D)*Real.log p/p := by
    calc
      _ ≤ A*(C*Real.log p/p)+D/p :=
        add_le_add_left (mul_le_mul_of_nonneg_left hrate hA) _
      _ ≤ (A*C+D)*Real.log p/p := by
        have hh := mul_le_mul_of_nonneg_left hl hD
        apply (le_div_iff₀ hp0).mpr
        field_simp at *
        nlinarith
  calc
    _ ≤ (A*circleApproximationRate p κ m η+D/p)/b :=
      div_le_div_of_nonneg_left (by positivity) hb hprod
    _ ≤ ((A*C+D)*Real.log p/p)/b := div_le_div_of_nonneg_right he hb.le
    _ ≤ ((A*C+D)/b+1)*Real.log p/p := by
      have hlog0 : 0 ≤ Real.log p := by linarith
      have hn : 0 ≤ Real.log p/p := div_nonneg hlog0 hp0.le
      calc
        _ = ((A*C+D)/b)*(Real.log p/p) := by ring
        _ ≤ (((A*C+D)/b)+1)*(Real.log p/p) := by nlinarith
        _ = _ := by ring

end RadialPower.ReducedC1
