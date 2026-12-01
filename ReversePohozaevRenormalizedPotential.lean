import SignedGreenLogKernel
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open DifferentialGeometry.Analysis

namespace RadialPower.ReversePohozaev

private theorem renormalized_log_tail_bound (x y : ℂ)
    (hy : 2 * (‖x‖ + 1) < ‖y‖) :
    |Real.log ‖x - y‖ - Real.log (1 + ‖y‖)| ≤ Real.log 3 := by
  have hx0 := norm_nonneg x
  have hy0 := norm_nonneg y
  have hu : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
  have hl : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le x (x - y)
  have ha : 0 < ‖x - y‖ := by linarith
  have hb : 0 < 1 + ‖y‖ := by positivity
  have hq0 : 0 < ‖x - y‖ / (1 + ‖y‖) := div_pos ha hb
  have hq_lower : (1 : ℝ) / 3 ≤ ‖x - y‖ / (1 + ‖y‖) := by
    apply (le_div_iff₀ hb).2
    linarith
  have hq_upper : ‖x - y‖ / (1 + ‖y‖) ≤ 2 := by
    apply (div_le_iff₀ hb).2
    linarith
  have hlog_lower :=
    Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 3) hq_lower
  have hlog_upper :=
    Real.log_le_log hq0 (hq_upper.trans (by norm_num : (2 : ℝ) ≤ 3))
  have hlog_third : Real.log ((1 : ℝ) / 3) = -Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  rw [hlog_third] at hlog_lower
  rw [← Real.log_div ha.ne' hb.ne']
  exact abs_le.mpr ⟨hlog_lower, hlog_upper⟩

/-- The logarithmic singularity is handled by local integrability, including
the value at the puncture prescribed by `Real.log_zero`. -/
private theorem integrableOn_translated_log_closedBall (x : ℂ) (R : ℝ) :
    IntegrableOn (fun y : ℂ => Real.log ‖x - y‖)
      (Metric.closedBall (0 : ℂ) R) := by
  let K : Set ℂ := Metric.closedBall 0 R
  let L : Set ℂ := Metric.closedBall 0 (‖x‖ + R)
  have hL : IsCompact L := isCompact_closedBall 0 (‖x‖ + R)
  have hlog : IntegrableOn (fun z : ℂ => Real.log ‖z‖) L :=
    locallyIntegrable_log_norm_complex.integrableOn_isCompact hL
  have hind :
      Integrable (L.indicator (fun z : ℂ => Real.log ‖z‖)) :=
    hlog.integrable_indicator hL.measurableSet
  have htrans :
      Integrable (fun y : ℂ =>
        L.indicator (fun z : ℂ => Real.log ‖z‖) (x - y)) :=
    hind.comp_sub_left x
  have heq :
      (fun y : ℂ => L.indicator (fun z : ℂ => Real.log ‖z‖) (x - y))
        =ᵐ[volume.restrict K] (fun y : ℂ => Real.log ‖x - y‖) := by
    apply ae_restrict_of_forall_mem (isCompact_closedBall (0 : ℂ) R).measurableSet
    intro y hy
    have hyR : ‖y‖ ≤ R := by
      simpa only [K, Metric.mem_closedBall, dist_zero_right] using hy
    have hxy : x - y ∈ L := by
      change dist (x - y) 0 ≤ ‖x‖ + R
      rw [dist_zero_right]
      apply (norm_sub_le x y).trans
      simpa only [add_comm] using add_le_add_left hyR ‖x‖
    exact Set.indicator_of_mem hxy _
  exact htrans.integrableOn.congr heq

/-- Every continuous integrable real density has an absolutely integrable
renormalized logarithmic kernel at every point of the complex plane. -/
theorem integrable_renormalized_log_kernel {f : ℂ → ℝ}
    (hf_cont : Continuous f) (hf_int : Integrable f) :
    ∀ x : ℂ, Integrable (fun y : ℂ =>
      f y * (Real.log ‖x - y‖ - Real.log (1 + ‖y‖))) := by
  intro x
  let R : ℝ := 2 * (‖x‖ + 1)
  let K : Set ℂ := Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hK_meas : MeasurableSet K := hK.measurableSet
  have hlog_cont : Continuous (fun y : ℂ => Real.log (1 + ‖y‖)) := by
    apply (continuous_const.add continuous_norm).log
    intro y
    exact ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖y‖)
  have hlocal_log :
      IntegrableOn (fun y : ℂ => f y * Real.log ‖x - y‖) K := by
    have h :=
      (integrableOn_translated_log_closedBall x R).mul_continuousOn
        hf_cont.continuousOn hK
    simpa only [mul_comm] using h
  have hlocal_reference :
      IntegrableOn (fun y : ℂ => f y * Real.log (1 + ‖y‖)) K :=
    (hf_cont.mul hlog_cont).continuousOn.integrableOn_compact hK
  have hlocal :
      IntegrableOn (fun y : ℂ =>
        f y * (Real.log ‖x - y‖ - Real.log (1 + ‖y‖))) K := by
    have hsub := hlocal_log.sub hlocal_reference
    change IntegrableOn (fun y : ℂ =>
      f y * Real.log ‖x - y‖ - f y * Real.log (1 + ‖y‖)) K at hsub
    simpa only [mul_sub] using hsub
  have hmeas :
      Measurable (fun y : ℂ =>
        f y * (Real.log ‖x - y‖ - Real.log (1 + ‖y‖))) :=
    hf_cont.measurable.mul
      ((Real.measurable_log.comp
        (continuous_const.sub continuous_id).norm.measurable).sub
        hlog_cont.measurable)
  have htail :
      IntegrableOn (fun y : ℂ =>
        f y * (Real.log ‖x - y‖ - Real.log (1 + ‖y‖))) Kᶜ := by
    have hdom :
        Integrable (fun y : ℂ => Real.log 3 * |f y|)
          (volume.restrict Kᶜ) :=
      (hf_int.abs.const_mul (Real.log 3)).integrableOn
    apply hdom.mono' hmeas.aestronglyMeasurable
    apply ae_restrict_of_forall_mem hK_meas.compl
    intro y hy
    have hyR : R < ‖y‖ := by
      have hn : ¬ ‖y‖ ≤ R := by
        simpa only [K, Set.mem_compl_iff, Metric.mem_closedBall,
          dist_zero_right] using hy
      exact lt_of_not_ge hn
    have hb := renormalized_log_tail_bound x y hyR
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |f y| * |Real.log ‖x - y‖ - Real.log (1 + ‖y‖)| ≤
          |f y| * Real.log 3 :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = Real.log 3 * |f y| := mul_comm _ _
  have hunion := integrableOn_union.mpr ⟨hlocal, htail⟩
  simpa only [Set.union_compl_self, integrableOn_univ] using hunion

/-- The entire renormalized Newton potential of a real density. -/
def renormalizedLogPotential (f : ℂ → ℝ) (x : ℂ) : ℝ :=
  -(2 * Real.pi)⁻¹ *
    ∫ y : ℂ, f y * (Real.log ‖x - y‖ - Real.log (1 + ‖y‖))

theorem renormalizedLogPotential_integrand_integrable {f : ℂ → ℝ}
    (hf_cont : Continuous f) (hf_int : Integrable f) (x : ℂ) :
    Integrable (fun y : ℂ =>
      f y * (Real.log ‖x - y‖ - Real.log (1 + ‖y‖))) :=
  integrable_renormalized_log_kernel hf_cont hf_int x

end RadialPower.ReversePohozaev
