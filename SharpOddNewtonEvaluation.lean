import SharpSupportedHolder
import SharpOddNewtonAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace RadialPower.SharpSchauder

open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Schauder

private def evaluationBump (R : ℝ) (w : ℂ) : ℝ :=
  max 0 (R + 1 - ‖w‖)

private theorem evaluationBump_continuous (R : ℝ) :
    Continuous (evaluationBump R) := by
  unfold evaluationBump
  fun_prop

private theorem evaluationBump_compact (R : ℝ) :
    HasCompactSupport (evaluationBump R) := by
  have hs :
      Function.support (evaluationBump R) ⊆
        Metric.closedBall (0 : ℂ) (R + 1) := by
    intro w hw
    have hp : 0 < R + 1 - ‖w‖ := by
      by_contra h
      exact hw (by
        unfold evaluationBump
        exact max_eq_left (le_of_not_gt h))
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (show ‖w‖ ≤ R + 1 by linarith)
  change IsCompact (closure (Function.support (evaluationBump R)))
  exact (isCompact_closedBall (0 : ℂ) (R + 1)).of_isClosed_subset
    isClosed_closure
    (closure_minimal hs Metric.isClosed_closedBall)

private theorem evaluationBump_one_le {R : ℝ} {w : ℂ}
    (hw : w ∈ Metric.closedBall (0 : ℂ) R) :
    1 ≤ evaluationBump R w := by
  have hn : ‖w‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hw
  exact (by linarith : (1 : ℝ) ≤ R + 1 - ‖w‖).trans
    (le_max_right _ _)

private theorem supported_odd_norm_le
    {alpha : NNReal} {R : ℝ}
    (f : supportedHolderSubmodule (X := ℂ) alpha
      (Metric.closedBall 0 R)) (w : ℂ) :
    ‖oddReflection (fun v => f.1 v) w‖ ≤ ‖f‖ := by
  exact oddReflection_norm_le_of_bound
    (fun v _ => norm_supportedHolder_apply_le f v) w

private theorem supported_odd_eq_zero
    {alpha : NNReal} {R : ℝ}
    (f : supportedHolderSubmodule (X := ℂ) alpha
      (Metric.closedBall 0 R))
    {w : ℂ} (hw : w ∉ Metric.closedBall (0 : ℂ) R) :
    oddReflection (fun v => f.1 v) w = 0 := by
  have hnorm : ‖(starRingEnd ℂ) w‖ = ‖w‖ :=
    Complex.conjLIE.norm_map w
  have hc : (starRingEnd ℂ) w ∉ Metric.closedBall (0 : ℂ) R := by
    simpa only [Metric.mem_closedBall, dist_zero_right, hnorm] using hw
  have hf := f.2 w hw
  have hg := f.2 ((starRingEnd ℂ) w) hc
  by_cases hp : 0 < w.im <;> by_cases hn : w.im < 0 <;>
    simp [oddReflection, Set.indicator, hp, hn, hf, hg]

private def oddNewtonIntegral
    (alpha : NNReal) (hAlpha : 0 < alpha)
    (R : ℝ) (z : ℂ) :
    supportedHolderSubmodule (X := ℂ) alpha
      (Metric.closedBall 0 R) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    {
      toFun := fun f =>
        ∫ w : ℂ, oddReflection (fun v => f.1 v) w *
          Real.log ‖z - w‖
      map_add' := by
        intro f g
        have hcf := supportedHolder_hasCompactSupport
          (isCompact_closedBall (0 : ℂ) R) f
        have hcg := supportedHolder_hasCompactSupport
          (isCompact_closedBall (0 : ℂ) R) g
        have hf := (supportedHolder_holderWith f).continuous hAlpha
        have hg := (supportedHolder_holderWith g).continuous hAlpha
        change
          (∫ w : ℂ,
            oddReflection
              ((fun v => f.1 v) + (fun v => g.1 v)) w *
                Real.log ‖z - w‖) = _
        rw [oddReflection_add_real]
        simp only [Pi.add_apply, add_mul]
        exact integral_add
          (compact_continuous_odd_log_integrable hcf hf z)
          (compact_continuous_odd_log_integrable hcg hg z)
      map_smul' := by
        intro a f
        change
          (∫ w : ℂ,
            oddReflection (a • (fun v => f.1 v)) w *
              Real.log ‖z - w‖) =
            a * (∫ w : ℂ,
              oddReflection (fun v => f.1 v) w *
                Real.log ‖z - w‖)
        rw [oddReflection_smul_real]
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
        exact integral_const_mul _ _
    }
    (∫ w : ℂ, ‖evaluationBump R w * Real.log ‖z - w‖‖)
    (by
      intro f
      change
        ‖∫ w : ℂ, oddReflection (fun v => f.1 v) w *
          Real.log ‖z - w‖‖ ≤
          (∫ w : ℂ, ‖evaluationBump R w * Real.log ‖z - w‖‖) * ‖f‖
      have hi :
          Integrable
            (fun w : ℂ =>
              ‖evaluationBump R w * Real.log ‖z - w‖‖) :=
        (compact_continuous_log_integrable
          (evaluationBump_compact R)
          (evaluationBump_continuous R) z).norm
      have hb :
          ∀ w : ℂ,
            ‖oddReflection (fun v => f.1 v) w *
                Real.log ‖z - w‖‖ ≤
              ‖f‖ * ‖evaluationBump R w *
                Real.log ‖z - w‖‖ := by
        intro w
        by_cases hw : w ∈ Metric.closedBall (0 : ℂ) R
        · have hbn : 1 ≤ ‖evaluationBump R w‖ := by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
            exact evaluationBump_one_le hw
          have hodd :
              ‖oddReflection (fun v => f.1 v) w‖ ≤
                ‖f‖ * ‖evaluationBump R w‖ :=
            (supported_odd_norm_le f w).trans
              (by
                simpa only [mul_one] using
                  mul_le_mul_of_nonneg_left hbn (norm_nonneg f))
          simpa only [norm_mul, mul_assoc] using
            mul_le_mul_of_nonneg_right hodd
              (norm_nonneg (Real.log ‖z - w‖))
        · rw [supported_odd_eq_zero f hw, zero_mul, norm_zero]
          exact mul_nonneg (norm_nonneg f) (norm_nonneg _)
      have hbound := norm_integral_le_of_norm_le
        (hi.const_mul ‖f‖) (Eventually.of_forall hb)
      rw [integral_const_mul] at hbound
      simpa only [mul_comm] using hbound)

@[simp]
private theorem oddNewtonIntegral_apply
    (alpha : NNReal) (hAlpha : 0 < alpha)
    (R : ℝ) (z : ℂ)
    (f : supportedHolderSubmodule (X := ℂ) alpha
      (Metric.closedBall 0 R)) :
    oddNewtonIntegral alpha hAlpha R z f =
      ∫ w : ℂ, oddReflection (fun v => f.1 v) w *
        Real.log ‖z - w‖ :=
  rfl

/-- Evaluation of the literal odd Newton potential on fixed-supported
bounded Hölder data. -/
def oddNewtonEvaluation
    (alpha : NNReal) (hAlpha : 0 < alpha)
    (R : ℝ) (_hR : 0 < R) (z : ℂ) :
    supportedHolderSubmodule (X := ℂ) alpha
      (Metric.closedBall 0 R) →L[ℝ] ℝ where
  toLinearMap :=
    {
      toFun := fun f =>
        logarithmicPotential (oddReflection (fun w => f.1 w)) z
      map_add' := by
        intro f g
        have hcf := supportedHolder_hasCompactSupport
          (isCompact_closedBall (0 : ℂ) R) f
        have hcg := supportedHolder_hasCompactSupport
          (isCompact_closedBall (0 : ℂ) R) g
        have hf := (supportedHolder_holderWith f).continuous hAlpha
        have hg := (supportedHolder_holderWith g).continuous hAlpha
        exact congrFun (oddNewton_add hcf hf hcg hg) z
      map_smul' := by
        intro a f
        exact congrFun (oddNewton_smul a (fun w => f.1 w)) z
    }
  cont := by
    have hcont := (oddNewtonIntegral alpha hAlpha R z).continuous
    change Continuous
      (fun f : supportedHolderSubmodule (X := ℂ) alpha
          (Metric.closedBall 0 R) =>
        logarithmicPotential (oddReflection (fun w => f.1 w)) z)
    unfold logarithmicPotential
    simp_rw [← oddNewtonIntegral_apply alpha hAlpha R z]
    fun_prop

@[simp]
theorem oddNewtonEvaluation_apply
    (alpha : NNReal) (hAlpha : 0 < alpha)
    (R : ℝ) (hR : 0 < R) (z : ℂ)
    (f : supportedHolderSubmodule (X := ℂ) alpha
      (Metric.closedBall 0 R)) :
    oddNewtonEvaluation alpha hAlpha R hR z f =
      logarithmicPotential (oddReflection (fun w => f.1 w)) z :=
  rfl

theorem oddNewtonEvaluation_continuous
    (alpha : NNReal) (hAlpha : 0 < alpha)
    (R : ℝ) (hR : 0 < R) (z : ℂ) :
    Continuous
      (fun f : supportedHolderSubmodule (X := ℂ) alpha
          (Metric.closedBall 0 R) =>
        logarithmicPotential (oddReflection (fun w => f.1 w)) z) :=
  (oddNewtonEvaluation alpha hAlpha R hR z).continuous

end RadialPower.SharpSchauder
