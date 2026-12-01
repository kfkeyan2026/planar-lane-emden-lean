import Mathlib
import SignedGreenHolderTaylor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section

open MeasureTheory Set Metric
open scoped Topology

namespace RadialPower.SignedGreen

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem normed_bump_first_moment (b : ContDiffBump (0 : E)) :
    (∫ y : E, b.normed volume y • y) = 0 := by
  have hi : Integrable (fun y : E => b.normed volume y • y) volume :=
    (b.continuous_normed.smul continuous_id).integrable_of_hasCompactSupport
      (b.hasCompactSupport_normed.smul_right)
  have hn :
      (∫ y : E, b.normed volume y • y) =
        -(∫ y : E, b.normed volume y • y) := by
    have hh := MeasureTheory.integral_neg_eq_self
      (fun y : E => b.normed volume y • y) volume
    have he :
        (∫ y : E, b.normed volume (-y) • (-y)) =
          -(∫ y : E, b.normed volume y • y) := by
      simp only [b.normed_neg, smul_neg, integral_neg]
    exact hh.symm.trans he
  have hz : (2 : ℝ) • (∫ y : E, b.normed volume y • y) = 0 := by
    rw [two_smul]
    conv_lhs => lhs; rw [hn]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem normed_bump_holder_approx (b : ContDiffBump (0 : E))
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) {x : E} {H α : ℝ}
    (hH : 0 ≤ H) (hα : 0 ≤ α)
    (hhold : ∀ y ∈ Metric.closedBall x b.rOut, ∀ z ∈ Metric.closedBall x b.rOut,
      ‖fderiv ℝ f y-fderiv ℝ f z‖ ≤ H*‖y-z‖^α) :
    |(∫ y : E, b.normed volume y*f (x-y))-f x| ≤ H*b.rOut^α*b.rOut := by
  let D : E →L[ℝ] ℝ := fderiv ℝ f x
  let r : E → ℝ := fun y => f (x - y) - f x + D y
  let C : ℝ := H * b.rOut ^ α * b.rOut
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hcshift : Continuous (fun y : E => f (x - y)) :=
    hf.continuous.comp (continuous_const.sub continuous_id)
  have hcr : Continuous r :=
    (hcshift.sub continuous_const).add D.continuous
  have hiF : Integrable (fun y : E => b.normed volume y * f (x - y)) volume :=
    (b.continuous_normed.mul hcshift).integrable_of_hasCompactSupport
      (b.hasCompactSupport_normed.mul_right)
  have hiConst : Integrable (fun y : E => b.normed volume y * f x) volume :=
    b.integrable_normed.mul_const (f x)
  have hiLin : Integrable (fun y : E => b.normed volume y * D y) volume :=
    (b.continuous_normed.mul D.continuous).integrable_of_hasCompactSupport
      (b.hasCompactSupport_normed.mul_right)
  have hir : Integrable (fun y : E => b.normed volume y * r y) volume :=
    (b.continuous_normed.mul hcr).integrable_of_hasCompactSupport
      (b.hasCompactSupport_normed.mul_right)
  have hiMoment : Integrable (fun y : E => b.normed volume y • y) volume :=
    (b.continuous_normed.smul continuous_id).integrable_of_hasCompactSupport
      (b.hasCompactSupport_normed.smul_right)
  have hlinzero : (∫ y : E, b.normed volume y * D y) = 0 := by
    calc
      (∫ y : E, b.normed volume y * D y) =
          ∫ y : E, D (b.normed volume y • y) := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall (fun y => by simp)
      _ = D (∫ y : E, b.normed volume y • y) :=
        D.integral_comp_comm hiMoment
      _ = 0 := by rw [normed_bump_first_moment]; simp
  have hrbound (y : E) (hy : b.normed volume y ≠ 0) : |r y| ≤ C := by
    have hys : y ∈ Function.support (b.normed volume) := hy
    rw [b.support_normed_eq] at hys
    have hyn : ‖y‖ < b.rOut := by
      simpa only [Metric.mem_ball, dist_zero_right] using hys
    have hx : x ∈ Metric.closedBall x b.rOut := by
      simp only [Metric.mem_closedBall, dist_self]
      exact b.rOut_pos.le
    have he : x - y - x = -y := by abel
    have hxy : x - y ∈ Metric.closedBall x b.rOut := by
      rw [Metric.mem_closedBall, dist_eq_norm, he, norm_neg]
      exact hyn.le
    have ht := holder_first_order_taylor
      (convex_closedBall x b.rOut)
      (fun z (_hz : z ∈ Metric.closedBall x b.rOut) =>
        (hdiff z).hasFDerivAt.hasFDerivWithinAt)
      hH hα hhold hx hxy
    have ht' : |r y| ≤ H * ‖y‖ ^ α * ‖y‖ := by
      simpa only [r, D, he, ContinuousLinearMap.map_neg,
        sub_neg_eq_add, norm_neg, Real.norm_eq_abs] using ht
    have hp : H * ‖y‖ ^ α ≤ H * b.rOut ^ α :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg y) hyn.le hα) hH
    exact ht'.trans
      (mul_le_mul hp hyn.le (norm_nonneg y)
        (mul_nonneg hH (Real.rpow_nonneg b.rOut_pos.le α)))
  have hpoint (y : E) :
      ‖b.normed volume y * r y‖ ≤ b.normed volume y * C := by
    by_cases hy : b.normed volume y = 0
    · simp [hy]
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (b.nonneg_normed y)]
      exact mul_le_mul_of_nonneg_left (hrbound y hy) (b.nonneg_normed y)
  have hbound : ‖∫ y : E, b.normed volume y * r y‖ ≤ C := by
    calc
      ‖∫ y : E, b.normed volume y * r y‖ ≤
          ∫ y : E, ‖b.normed volume y * r y‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ y : E, b.normed volume y * C :=
        integral_mono hir.norm (b.integrable_normed.mul_const C) hpoint
      _ = C := by rw [integral_mul_const, b.integral_normed, one_mul]
  have hidentity :
      (∫ y : E, b.normed volume y * r y) =
        (∫ y : E, b.normed volume y * f (x - y)) - f x := by
    calc
      (∫ y : E, b.normed volume y * r y) =
          ∫ y : E,
            (b.normed volume y * f (x - y) - b.normed volume y * f x) +
              b.normed volume y * D y := by
                apply integral_congr_ae
                exact Filter.Eventually.of_forall (fun y => by dsimp [r]; ring)
      _ = (∫ y : E, b.normed volume y * f (x - y)) - f x := by
        rw [integral_add
          (f := fun y : E =>
            b.normed volume y * f (x - y) - b.normed volume y * f x)
          (g := fun y : E => b.normed volume y * D y)
          (hiF.sub hiConst) hiLin]
        rw [integral_sub
          (f := fun y : E => b.normed volume y * f (x - y))
          (g := fun y : E => b.normed volume y * f x)
          hiF hiConst]
        rw [integral_mul_const, b.integral_normed, hlinzero]
        ring
  rw [hidentity, Real.norm_eq_abs] at hbound
  exact hbound

end RadialPower.SignedGreen
