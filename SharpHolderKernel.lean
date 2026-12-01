import SignedGreenRieszTranslate
import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace RadialPower.SharpSchauder

open Set Filter MeasureTheory Metric
open scoped Topology

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def logHessianEntry (i j : Fin 2) (y : Plane) : ℝ :=
  ((if i = j then ‖y‖ ^ 2 else 0) - 2 * y i * y j) / ‖y‖ ^ 4

theorem abs_logHessianEntry_le (i j : Fin 2) {y : Plane} (hy : y ≠ 0) :
    |logHessianEntry i j y| ≤ 3 * ‖y‖ ^ (-2 : ℝ) := by
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hi : |y i| ≤ ‖y‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  have hj : |y j| ≤ ‖y‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y j
  have hprod : |y i| * |y j| ≤ ‖y‖ ^ 2 := by
    calc
      |y i| * |y j| ≤ ‖y‖ * ‖y‖ :=
        mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
      _ = ‖y‖ ^ 2 := by ring
  have hdiag : |(if i = j then ‖y‖ ^ 2 else 0 : ℝ)| ≤ ‖y‖ ^ 2 := by
    split_ifs
    · rw [abs_of_nonneg (sq_nonneg ‖y‖)]
    · rw [abs_zero]
      exact sq_nonneg ‖y‖
  have hcross : |2 * y i * y j| ≤ 2 * ‖y‖ ^ 2 := by
    calc
      |2 * y i * y j| = 2 * |y i| * |y j| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * ‖y‖ ^ 2 := by nlinarith [hprod]
  have hnum :
      |(if i = j then ‖y‖ ^ 2 else 0) - 2 * y i * y j| ≤
        3 * ‖y‖ ^ 2 := by
    calc
      |(if i = j then ‖y‖ ^ 2 else 0) - 2 * y i * y j| ≤
          |(if i = j then ‖y‖ ^ 2 else 0 : ℝ)| + |2 * y i * y j| := by
        simpa only [Real.norm_eq_abs] using
          (norm_sub_le ((if i = j then ‖y‖ ^ 2 else 0) : ℝ) (2 * y i * y j))
      _ ≤ 3 * ‖y‖ ^ 2 := by linarith
  have hrpow : ‖y‖ ^ (-2 : ℝ) = (‖y‖ ^ 2)⁻¹ := by
    rw [Real.rpow_neg (norm_nonneg y), Real.rpow_ofNat]
  calc
    |logHessianEntry i j y| =
        |(if i = j then ‖y‖ ^ 2 else 0) - 2 * y i * y j| / ‖y‖ ^ 4 := by
      rw [logHessianEntry, abs_div, abs_of_pos (pow_pos hn 4)]
    _ ≤ (3 * ‖y‖ ^ 2) / ‖y‖ ^ 4 :=
      div_le_div_of_nonneg_right hnum (le_of_lt (pow_pos hn 4))
    _ = 3 * ‖y‖ ^ (-2 : ℝ) := by
      rw [hrpow]
      field_simp [ne_of_gt hn]

private theorem sharpHolderKernel_measurable_entry (i j : Fin 2) :
    Measurable (logHessianEntry i j) := by
  have hnum :
      Continuous (fun y : Plane =>
        (if i = j then ‖y‖ ^ 2 else 0) - 2 * y i * y j) := by
    split_ifs <;> fun_prop
  have hden : Continuous (fun y : Plane => ‖y‖ ^ 4) := by
    fun_prop
  exact hnum.measurable.div hden.measurable

private theorem sharpHolderKernel_compensated_bound
    (α H : ℝ) (hH : 0 ≤ H) (f : Plane → ℝ)
    (hf : ∀ u v, |f u - f v| ≤ H * ‖u - v‖ ^ α)
    (x : Plane) (i j : Fin 2) (y : Plane) :
    |logHessianEntry i j y * (f (x - y) - f x)| ≤
      (3 * H) * ‖y‖ ^ (α - 2) := by
  by_cases hy : y = 0
  · subst y
    have hzero : logHessianEntry i j (0 : Plane) = 0 := by
      simp [logHessianEntry]
    rw [hzero, zero_mul, abs_zero]
    exact mul_nonneg
      (mul_nonneg (by norm_num) hH)
      (Real.rpow_nonneg (norm_nonneg (0 : Plane)) _)
  · have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hdiff : |f (x - y) - f x| ≤ H * ‖y‖ ^ α := by
      have heq : x - y - x = -y := by abel
      simpa only [heq, norm_neg] using hf (x - y) x
    have hpower :
        ‖y‖ ^ (-2 : ℝ) * ‖y‖ ^ α = ‖y‖ ^ (α - 2) := by
      rw [← Real.rpow_add hn]
      congr 1
      ring
    calc
      |logHessianEntry i j y * (f (x - y) - f x)| =
          |logHessianEntry i j y| * |f (x - y) - f x| := abs_mul _ _
      _ ≤ (3 * ‖y‖ ^ (-2 : ℝ)) * (H * ‖y‖ ^ α) :=
        mul_le_mul (abs_logHessianEntry_le i j hy) hdiff
          (abs_nonneg _) (by positivity)
      _ = (3 * H) * (‖y‖ ^ (-2 : ℝ) * ‖y‖ ^ α) := by ring
      _ = (3 * H) * ‖y‖ ^ (α - 2) := by rw [hpower]

theorem compensated_logHessian_integrable
    (α R : ℝ) (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : Plane → ℝ) (H : ℝ), 0 ≤ H → Continuous f →
        (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) →
        ∀ (x : Plane) (i j : Fin 2),
          IntegrableOn
            (fun y => logHessianEntry i j y * (f (x - y) - f x))
            (Metric.closedBall (0 : Plane) R) ∧
          |∫ y in Metric.closedBall (0 : Plane) R,
            logHessianEntry i j y * (f (x - y) - f x)| ≤ C * H := by
  have hb : 0 < 2 - α := by linarith
  have hb2 : 2 - α < 2 := by linarith
  obtain ⟨D, hD, hRiesz⟩ :=
    RadialPower.SignedGreen.signedGreenRieszTranslate
      (2 - α) R hb hb2 hR
  have hcenter : ‖(0 : Plane)‖ ≤ R := by
    simpa only [norm_zero] using hR.le
  obtain ⟨hk, hkbound⟩ := hRiesz (0 : Plane) hcenter
  have hexp : -(2 - α) = α - 2 := by ring
  have hk' :
      IntegrableOn (fun y : Plane => ‖y‖ ^ (α - 2))
        (closedBall (0 : Plane) R) := by
    simpa only [zero_sub, norm_neg, hexp] using hk
  have hkbound' :
      (∫ y in closedBall (0 : Plane) R, ‖y‖ ^ (α - 2)) ≤ D := by
    simpa only [zero_sub, norm_neg, hexp] using hkbound
  refine ⟨3 * D, mul_pos (by norm_num) hD, ?_⟩
  intro f H hH hf hHolder x i j
  have hcomp : Continuous (fun y : Plane => f (x - y) - f x) := by
    exact (hf.comp (continuous_const.sub continuous_id)).sub continuous_const
  have hmeas :
      Measurable (fun y : Plane =>
        logHessianEntry i j y * (f (x - y) - f x)) :=
    (sharpHolderKernel_measurable_entry i j).mul hcomp.measurable
  have hdom :
      ∀ y : Plane,
        ‖logHessianEntry i j y * (f (x - y) - f x)‖ ≤
          (3 * H) * ‖y‖ ^ (α - 2) := by
    intro y
    rw [Real.norm_eq_abs]
    exact sharpHolderKernel_compensated_bound α H hH f hHolder x i j y
  have hmajorant :
      IntegrableOn (fun y : Plane => (3 * H) * ‖y‖ ^ (α - 2))
        (closedBall (0 : Plane) R) :=
    hk'.const_mul (3 * H)
  have htarget :
      IntegrableOn
        (fun y : Plane => logHessianEntry i j y * (f (x - y) - f x))
        (closedBall (0 : Plane) R) :=
    hmajorant.mono' hmeas.aestronglyMeasurable (Eventually.of_forall hdom)
  refine ⟨htarget, ?_⟩
  calc
    |∫ y in closedBall (0 : Plane) R,
        logHessianEntry i j y * (f (x - y) - f x)| ≤
        ∫ y in closedBall (0 : Plane) R, (3 * H) * ‖y‖ ^ (α - 2) := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_of_norm_le hmajorant (Eventually.of_forall hdom))
    _ = (3 * H) *
        (∫ y in closedBall (0 : Plane) R, ‖y‖ ^ (α - 2)) := by
      rw [integral_const_mul]
    _ ≤ (3 * H) * D :=
      mul_le_mul_of_nonneg_left hkbound' (mul_nonneg (by norm_num) hH)
    _ = (3 * D) * H := by ring

end RadialPower.SharpSchauder
