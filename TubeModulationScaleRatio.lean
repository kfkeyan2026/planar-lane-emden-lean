import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section

open Set

namespace RadialPower.TubeModulation

theorem exponential_scale_ratio_of_fderiv_bound
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} (hS : Convex ℝ S) (L : X → ℝ)
    (hL : ∀ x ∈ S, DifferentiableAt ℝ L x)
    {M : ℝ} (_hM : 0 ≤ M) (hDL : ∀ x ∈ S, ‖fderiv ℝ L x‖ ≤ M)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) (a : ℝ) :
    let δ := fun z => Real.exp (-(a + L z))
    Real.exp (-(M * ‖y-x‖)) ≤ δ y / δ x ∧
      δ y / δ x ≤ Real.exp (M * ‖y-x‖) := by
  dsimp only
  have hbound : |L y - L x| ≤ M * ‖y - x‖ := by
    simpa only [Real.norm_eq_abs] using
      hS.norm_image_sub_le_of_norm_fderiv_le hL hDL hx hy
  have hratio :
      Real.exp (-(a + L y)) / Real.exp (-(a + L x)) =
        Real.exp (-(L y - L x)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hratio]
  have hlo := (abs_le.mp hbound).1
  have hhi := (abs_le.mp hbound).2
  constructor
  · apply Real.exp_le_exp.mpr
    linarith
  · apply Real.exp_le_exp.mpr
    linarith

theorem exponential_scale_ratio_sub_one_of_fderiv_bound
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} (hS : Convex ℝ S) (L : X → ℝ)
    (hL : ∀ x ∈ S, DifferentiableAt ℝ L x)
    {M : ℝ} (_hM : 0 ≤ M) (hDL : ∀ x ∈ S, ‖fderiv ℝ L x‖ ≤ M)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) (a : ℝ)
    (hsmall : M * ‖y-x‖ ≤ 1) :
    |Real.exp (-(a+L y)) / Real.exp (-(a+L x)) - 1| ≤
      Real.exp 1 * M * ‖y-x‖ := by
  have hbound : |L y - L x| ≤ M * ‖y - x‖ := by
    simpa only [Real.norm_eq_abs] using
      hS.norm_image_sub_le_of_norm_fderiv_le hL hDL hx hy
  have htbound : |-(L y - L x)| ≤ M * ‖y - x‖ := by
    simpa only [abs_neg] using hbound
  have htmem : -(L y - L x) ∈ Icc (-1 : ℝ) 1 := by
    have ht := abs_le.mp (htbound.trans hsmall)
    exact ht
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> norm_num
  have hexp :
      ∀ t ∈ Icc (-1 : ℝ) 1, DifferentiableAt ℝ Real.exp t := by
    intro t _
    exact (Real.hasDerivAt_exp t).differentiableAt
  have hDexp :
      ∀ t ∈ Icc (-1 : ℝ) 1, ‖fderiv ℝ Real.exp t‖ ≤ Real.exp 1 := by
    intro t ht
    rw [← norm_deriv_eq_norm_fderiv]
    simpa only [Real.deriv_exp, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos t)] using
      (Real.exp_le_exp.mpr ht.2)
  have hmean :=
    (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
      hexp hDexp hzero htmem
  have hnear :
      |Real.exp (-(L y - L x)) - 1| ≤
        Real.exp 1 * |-(L y - L x)| := by
    simpa only [Real.exp_zero, sub_zero, Real.norm_eq_abs] using hmean
  have hratio :
      Real.exp (-(a + L y)) / Real.exp (-(a + L x)) =
        Real.exp (-(L y - L x)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hratio]
  calc
    |Real.exp (-(L y - L x)) - 1|
        ≤ Real.exp 1 * |-(L y - L x)| := hnear
    _ ≤ Real.exp 1 * (M * ‖y - x‖) :=
      mul_le_mul_of_nonneg_left htbound (le_of_lt (Real.exp_pos 1))
    _ = Real.exp 1 * M * ‖y - x‖ := by ring

end RadialPower.TubeModulation
