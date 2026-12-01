import NonlinearPhysicalSecondDerivative
import ResidualSuperexponential

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set
namespace RadialPower.Residual

/-- Genuine second derivatives on a small signed background are uniformly
superexponential, including every positive-part threshold crossing. -/
theorem uniform_small_second_derivatives {C C₀ k₀ k₁ M : ℝ}
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hk₀ : 0 < k₀) (hM : 0 ≤ M) :
    ∃ P : ℝ, 0 < P ∧ ∀ p κ : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
      2 < p ∧ 2 < κ*p ∧ ∀ U V hU hV : ℝ,
      |U|+|V| ≤ C/p → |hU| ≤ C₀/p → |hV| ≤ C₀/p →
      |deriv (deriv (fun t : ℝ => (max t 0)^p)) (V+hV)|+
        |deriv (deriv (fun t : ℝ => (max t 0)^(κ*p))) (U+hU)| ≤ Real.exp (-M*p) := by
  obtain ⟨P,hP,hs⟩ := uniform_superexponential (C+C₀) ((min k₀ 1)/2) (M+2)
    (add_nonneg hC hC₀) (by positivity) (by positivity)
  refine ⟨max P (1+k₁^2),hP.trans_le (le_max_left _ _),?_⟩
  intro p κ hp hκ
  have hpP : P ≤ p := (le_max_left _ _).trans hp
  have hVp := hs p (1/2) hpP (by linarith [min_le_right k₀ 1])
  have hUp := hs p (κ/2) hpP (by linarith [min_le_left k₀ 1,hκ.1])
  have hp4 : 4 ≤ p := by linarith [hVp.2.1]
  have hq4 : 4 ≤ κ*p := by nlinarith [hUp.2.1]
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < κ := hk₀.trans_le hκ.1
  have hk1 : 0 < k₁ := hk0.trans_le hκ.2
  have hq0 : 0 < κ*p := mul_pos hk0 hp0
  refine ⟨by linarith,by linarith,?_⟩
  intro U V hU hV hUV hhU hhV
  have hxV : max (V+hV) 0 ≤ (C+C₀)/p := by
    apply max_le
    · calc
        _ ≤ |V|+|hV| := (le_abs_self _).trans (abs_add_le _ _)
        _ ≤ C/p+C₀/p := add_le_add ((le_add_of_nonneg_left (abs_nonneg U)).trans hUV) hhV
        _ = _ := by ring
    · positivity
  have hxU : max (U+hU) 0 ≤ (C+C₀)/p := by
    apply max_le
    · calc
        _ ≤ |U|+|hU| := (le_abs_self _).trans (abs_add_le _ _)
        _ ≤ C/p+C₀/p := add_le_add ((le_add_of_nonneg_right (abs_nonneg V)).trans hUV) hhU
        _ = _ := by ring
    · positivity
  have hv : p*(max (V+hV) 0)^(p-2) ≤ Real.exp (-(M+2)*p) := by
    apply (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_max_right _ _) hxV (by linarith)) hp0.le).trans
    apply (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge' hVp.2.2.1 hVp.2.2.2.1
        (by linarith : 0 ≤ (1/2)*p-1) (by linarith : (1/2)*p-1 ≤ p-2)) hp0.le).trans
    exact hVp.2.2.2.2
  have hu : p*(max (U+hU) 0)^(κ*p-2) ≤ Real.exp (-(M+2)*p) := by
    apply (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_max_right _ _) hxU (by linarith)) hp0.le).trans
    apply (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge' hUp.2.2.1 hUp.2.2.2.1
        (by nlinarith : 0 ≤ (κ/2)*p-1) (by nlinarith : (κ/2)*p-1 ≤ κ*p-2)) hp0.le).trans
    exact hUp.2.2.2.2
  have hpm1 : 0 ≤ p-1 := by linarith
  have hqm1 : 0 ≤ κ*p-1 := by linarith
  rw [second_deriv_positive_part_power (by linarith),second_deriv_positive_part_power (by linarith),
    abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  have hv' : p*(p-1)*(max (V+hV) 0)^(p-2) ≤ p*Real.exp (-(M+2)*p) := by
    have hh := mul_le_mul_of_nonneg_left hv (show 0 ≤ p-1 by linarith)
    nlinarith [Real.exp_pos (-(M+2)*p)]
  have hqcoef : (κ*p)*(κ*p-1) ≤ k₁^2*p^2 := by
    have hkp : κ*p ≤ k₁*p := mul_le_mul_of_nonneg_right hκ.2 hp0.le
    nlinarith [sq_nonneg (k₁*p-κ*p)]
  have hu' : (κ*p)*(κ*p-1)*(max (U+hU) 0)^(κ*p-2) ≤ k₁^2*p*Real.exp (-(M+2)*p) := by
    calc
      _ ≤ (k₁^2*p^2)*(max (U+hU) 0)^(κ*p-2) :=
        mul_le_mul_of_nonneg_right hqcoef (Real.rpow_nonneg (le_max_right _ _) _)
      _ = (k₁^2*p)*(p*(max (U+hU) 0)^(κ*p-2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
  have hcExp : 1+k₁^2 ≤ Real.exp p :=
    ((le_max_right _ _).trans hp).trans (by linarith [Real.add_one_le_exp p])
  have hpExp : p ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  calc
    _ ≤ ((1+k₁^2)*p)*Real.exp (-(M+2)*p) := by nlinarith [hv',hu']
    _ ≤ (Real.exp p*Real.exp p)*Real.exp (-(M+2)*p) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hcExp hpExp hp0.le (Real.exp_pos p).le)
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring

end RadialPower.Residual
