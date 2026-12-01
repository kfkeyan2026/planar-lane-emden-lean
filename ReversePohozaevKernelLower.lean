import ReversePohozaevRenormalizedPotential
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology
open DifferentialGeometry.Analysis RadialPower.SignedGreen

namespace RadialPower.ReversePohozaev

private theorem log_div_one_add_lower {t : ℝ} (ht : 0 < t) :
    min (Real.log t) 0 - Real.log 2 ≤
      Real.log t - Real.log (1 + t) := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hone : 0 < 1 + t := by positivity
  by_cases hsmall : t ≤ 1
  · have hlogt : Real.log t ≤ 0 := by
      simpa only [Real.log_one] using Real.log_le_log ht hsmall
    have hlogone : Real.log (1 + t) ≤ Real.log 2 :=
      Real.log_le_log hone (by linarith)
    rw [min_eq_left hlogt]
    linarith
  · have hlarge : 1 ≤ t := le_of_lt (lt_of_not_ge hsmall)
    have hlogt : 0 ≤ Real.log t := Real.log_nonneg hlarge
    have hbound : 1 + t ≤ 2 * t := by linarith
    have hlogone : Real.log (1 + t) ≤ Real.log 2 + Real.log t := by
      have h := Real.log_le_log hone hbound
      rw [Real.log_mul htwo.ne' ht.ne'] at h
      exact h
    rw [min_eq_right hlogt]
    linarith

/-- A global lower estimate for the actual renormalized logarithmic kernel. -/
theorem renormalized_log_kernel_lower (x y : ℂ) :
    -Real.log (1 + ‖x‖) - Real.log 2 +
        min (Real.log ‖x - y‖) 0 ≤
      Real.log ‖x - y‖ - Real.log (1 + ‖y‖) := by
  have htwo : 0 ≤ Real.log 2 :=
    Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  by_cases hxy : y = x
  · subst y
    simp only [sub_self, norm_zero, Real.log_zero, min_self]
    linarith
  · have ht : 0 < ‖x - y‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
    have hx : 0 < 1 + ‖x‖ := by positivity
    have hy : 0 < 1 + ‖y‖ := by positivity
    have htone : 0 < 1 + ‖x - y‖ := by positivity
    have htriangle : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le x (x - y)
    have hproduct :
        1 + ‖y‖ ≤ (1 + ‖x‖) * (1 + ‖x - y‖) := by
      have hnonneg : 0 ≤ ‖x‖ * ‖x - y‖ :=
        mul_nonneg (norm_nonneg x) (norm_nonneg (x - y))
      nlinarith
    have hlog :
        Real.log (1 + ‖y‖) ≤
          Real.log (1 + ‖x‖) + Real.log (1 + ‖x - y‖) := by
      have h := Real.log_le_log hy hproduct
      rw [Real.log_mul hx.ne' htone.ne'] at h
      exact h
    have hscalar := log_div_one_add_lower ht
    linarith

/-- A lower estimate uniform over a bounded set of source points. -/
theorem renormalized_log_kernel_lower_of_bounded
    (x y : ℂ) (R : ℝ) (hR : 0 ≤ R) (hyR : ‖y‖ ≤ R)
    (hxR : 2 * (R + 1) ≤ ‖x‖) :
    Real.log (1 + ‖x‖) - Real.log (4 * (1 + R)) ≤
      Real.log ‖x - y‖ - Real.log (1 + ‖y‖) := by
  have htriangle : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
    have h := norm_sub_le y (y - x)
    simpa only [sub_sub_cancel, norm_sub_rev] using h
  have hx : 0 < 1 + ‖x‖ := by positivity
  have hy : 0 < 1 + ‖y‖ := by positivity
  have hRp : 0 < 1 + R := by positivity
  have hfour : (0 : ℝ) < 4 := by norm_num
  have hlower : (1 + ‖x‖) / 4 ≤ ‖x - y‖ := by
    linarith
  have hquarter : 0 < (1 + ‖x‖) / 4 := div_pos hx hfour
  have hloglower :
      Real.log (1 + ‖x‖) - Real.log 4 ≤ Real.log ‖x - y‖ := by
    have h := Real.log_le_log hquarter hlower
    rw [Real.log_div hx.ne' hfour.ne'] at h
    exact h
  have hlogupper : Real.log (1 + ‖y‖) ≤ Real.log (1 + R) :=
    Real.log_le_log hy (by linarith)
  rw [Real.log_mul hfour.ne' hRp.ne']
  linarith

/-- The negative logarithmic singularity, cut off on the open unit ball.
Its value at zero uses `Real.log_zero`. -/
def negativeLogKernel (z : ℂ) : ℝ :=
  (Metric.ball (0 : ℂ) 1).indicator
    (fun w : ℂ => max (-Real.log ‖w‖) 0) z

theorem negativeLogKernel_nonneg (z : ℂ) :
    0 ≤ negativeLogKernel z := by
  unfold negativeLogKernel
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · rw [Set.indicator_of_mem hz]
    exact le_max_right _ _
  · rw [Set.indicator_of_notMem hz]

theorem measurable_negativeLogKernel :
    Measurable negativeLogKernel := by
  unfold negativeLogKernel
  exact
    ((Real.measurable_log.comp continuous_norm.measurable).neg.max
      measurable_const).indicator Metric.isOpen_ball.measurableSet

theorem integrable_negativeLogKernel :
    Integrable negativeLogKernel := by
  let K : Set ℂ := Metric.closedBall 0 1
  have hK : IsCompact K := isCompact_closedBall 0 1
  have hlog : IntegrableOn (fun z : ℂ => Real.log ‖z‖) K :=
    locallyIntegrable_log_norm_complex.integrableOn_isCompact hK
  have hball :
      IntegrableOn (fun z : ℂ => Real.log ‖z‖)
        (Metric.ball (0 : ℂ) 1) :=
    hlog.mono_set Metric.ball_subset_closedBall
  have hmax :
      IntegrableOn (fun z : ℂ => max (-Real.log ‖z‖) 0)
        (Metric.ball (0 : ℂ) 1) := by
    apply hball.abs.mono'
      ((Real.measurable_log.comp continuous_norm.measurable).neg.max
        measurable_const).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _))
  exact hmax.integrable_indicator Metric.isOpen_ball.measurableSet

theorem integrable_negativeLogKernel_sub_left (x : ℂ) :
    Integrable (fun y : ℂ => negativeLogKernel (x - y)) :=
  integrable_negativeLogKernel.comp_sub_left x

theorem integral_negativeLogKernel_sub_left (x : ℂ) :
    (∫ y : ℂ, negativeLogKernel (x - y)) =
      ∫ z : ℂ, negativeLogKernel z := by
  exact integral_sub_left_eq_self negativeLogKernel volume x

/-- A globally bounded continuous density gives an integrable translated
negative logarithmic singularity. -/
theorem integrable_mul_negativeLogKernel
    {f : ℂ → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : 0 ≤ M) (hf_nonneg : ∀ y, 0 ≤ f y)
    (hf_le : ∀ y, f y ≤ M) (x : ℂ) :
    Integrable (fun y : ℂ => f y * negativeLogKernel (x - y)) := by
  have hmajorant :
      Integrable (fun y : ℂ => M * negativeLogKernel (x - y)) :=
    (integrable_negativeLogKernel_sub_left x).const_mul M
  have hmeas :
      Measurable (fun y : ℂ => f y * negativeLogKernel (x - y)) :=
    hf.measurable.mul
      (measurable_negativeLogKernel.comp
        (continuous_const.sub continuous_id).measurable)
  apply hmajorant.mono' hmeas.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun y => by
    have hk := negativeLogKernel_nonneg (x - y)
    have hproduct : 0 ≤ f y * negativeLogKernel (x - y) :=
      mul_nonneg (hf_nonneg y) hk
    have hmajorant_nonneg : 0 ≤ M * negativeLogKernel (x - y) :=
      mul_nonneg hM hk
    rw [Real.norm_eq_abs, abs_of_nonneg hproduct]
    exact mul_le_mul_of_nonneg_right (hf_le y) hk)

/-- The translated singularity has a uniform integral bound depending only
on the global density bound. -/
theorem integral_mul_negativeLogKernel_le
    {f : ℂ → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : 0 ≤ M) (hf_nonneg : ∀ y, 0 ≤ f y)
    (hf_le : ∀ y, f y ≤ M) (x : ℂ) :
    (∫ y : ℂ, f y * negativeLogKernel (x - y)) ≤
      M * ∫ z : ℂ, negativeLogKernel z := by
  have hproduct :=
    integrable_mul_negativeLogKernel hf hM hf_nonneg hf_le x
  have hmajorant :
      Integrable (fun y : ℂ => M * negativeLogKernel (x - y)) :=
    (integrable_negativeLogKernel_sub_left x).const_mul M
  calc
    (∫ y : ℂ, f y * negativeLogKernel (x - y)) ≤
        ∫ y : ℂ, M * negativeLogKernel (x - y) :=
      integral_mono hproduct hmajorant (fun y =>
        mul_le_mul_of_nonneg_right (hf_le y)
          (negativeLogKernel_nonneg (x - y)))
    _ = M * ∫ y : ℂ, negativeLogKernel (x - y) := by
      rw [integral_const_mul]
    _ = M * ∫ z : ℂ, negativeLogKernel z := by
      rw [integral_negativeLogKernel_sub_left]

end RadialPower.ReversePohozaev
