import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

open MeasureTheory Filter
open scoped Topology

namespace RadialPower.ReversePohozaev

def T_R (R : ℝ) : Set ℂ := {y | 2 * R < ‖y‖}

noncomputable def L (f : ℂ → ℝ) (R : ℝ) (z : ℂ) : ℂ :=
  ∫ y in T_R R, (f y : ℂ) * Complex.log (1 - z / y)

lemma measurableSet_T_R (R : ℝ) : MeasurableSet (T_R R) := by
  exact measurableSet_lt measurable_const continuous_norm.measurable

private lemma tail_geometry
    {R : ℝ} (hR : 0 < R) {z y : ℂ}
    (hz : ‖z‖ < R) (hy : y ∈ T_R R) :
    y ≠ 0 ∧ ‖z / y‖ < 1 / 2 ∧ R < ‖z - y‖ := by
  change 2 * R < ‖y‖ at hy
  have hyn : 0 < ‖y‖ := by linarith
  have hy0 : y ≠ 0 := norm_pos_iff.mp hyn
  have hquot : ‖z / y‖ < 1 / 2 := by
    rw [norm_div, div_lt_iff₀ hyn]
    linarith
  have hsub := norm_sub_norm_le y z
  rw [norm_sub_rev y z] at hsub
  exact ⟨hy0, hquot, by linarith⟩

private lemma tail_slitPlane
    {R : ℝ} (hR : 0 < R) {z y : ℂ}
    (hz : ‖z‖ < R) (hy : y ∈ T_R R) :
    1 - z / y ∈ Complex.slitPlane := by
  have hq := (tail_geometry hR hz hy).2.1
  have hre : (z / y).re ≤ ‖z / y‖ := Complex.re_le_norm _
  have hp : 0 < (1 - z / y).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  simp_all [Complex.slitPlane]

private lemma tail_log_bound
    {R : ℝ} (hR : 0 < R) {z y : ℂ}
    (hz : ‖z‖ < R) (hy : y ∈ T_R R) :
    ‖Complex.log (1 - z / y)‖ ≤ 1 := by
  have hq := (tail_geometry hR hz hy).2.1
  have hn : ‖-(z / y)‖ ≤ 1 / 2 := by
    simpa only [norm_neg] using hq.le
  have hb := Complex.norm_log_one_add_half_le_self hn
  simp only [norm_neg, ← sub_eq_add_neg] at hb
  linarith

theorem integrable_log_tail
    {R : ℝ} (hR : 0 < R) {f : ℂ → ℝ}
    (hf_cont : Continuous f) (hf_int : Integrable f)
    {z : ℂ} (hz : ‖z‖ < R) :
    Integrable
      (fun y : ℂ => (f y : ℂ) * Complex.log (1 - z / y))
      (volume.restrict (T_R R)) := by
  have hm : Measurable
      (fun y : ℂ => (f y : ℂ) * Complex.log (1 - z / y)) := by
    exact (Complex.measurable_ofReal.comp hf_cont.measurable).mul
      (Complex.measurable_log.comp
        (measurable_const.sub (measurable_const.div measurable_id)))
  refine (hf_int.norm.restrict).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_T_R R)] with y hy
  rw [norm_mul, Complex.norm_real]
  calc
    |f y| * ‖Complex.log (1 - z / y)‖ ≤ |f y| * 1 :=
      mul_le_mul_of_nonneg_left (tail_log_bound hR hz hy) (abs_nonneg _)
    _ = ‖f y‖ := by simp [Real.norm_eq_abs]

private lemma tail_integrand_hasDerivAt
    {R : ℝ} (hR : 0 < R) (f : ℂ → ℝ)
    {z y : ℂ} (hz : ‖z‖ < R) (hy : y ∈ T_R R) :
    HasDerivAt
      (fun w : ℂ => (f y : ℂ) * Complex.log (1 - w / y))
      ((f y : ℂ) / (z - y)) z := by
  obtain ⟨hy0, _, hdist⟩ := tail_geometry hR hz hy
  have hzy : z - y ≠ 0 := norm_pos_iff.mp (lt_trans hR hdist)
  have hneg : -z + y ≠ 0 := by
    intro he
    apply hzy
    linear_combination -he
  have hone : (1 : ℂ) - z / y ≠ 0 := by
    intro he
    have he' : y - z = 0 := by
      field_simp [hy0] at he
      linear_combination he
    exact hzy (by linear_combination -he')
  have hd :=
    (((hasDerivAt_const z (1 : ℂ)).sub
      ((hasDerivAt_id z).div_const y)).clog
      (tail_slitPlane hR hz hy)).const_mul (f y : ℂ)
  have hd' :
      HasDerivAt
        (fun w : ℂ => (f y : ℂ) * Complex.log (1 - w / y))
        ((f y : ℂ) * ((0 - 1 / y) / (1 - z / y))) z := by
    simpa only [Pi.sub_apply, id_eq] using hd
  convert hd' using 1
  field_simp [hy0, hzy, hone, hneg]
  ring_nf
  field_simp [hneg]

theorem hasDerivAt_log_tail
    {R : ℝ} (hR : 0 < R) {f : ℂ → ℝ}
    (hf_cont : Continuous f) (hf_int : Integrable f)
    {z : ℂ} (hz : ‖z‖ < R) :
    HasDerivAt (L f R)
      (∫ y in T_R R, (f y : ℂ) / (z - y)) z := by
  let F : ℂ → ℂ → ℂ :=
    fun w y => (f y : ℂ) * Complex.log (1 - w / y)
  let F' : ℂ → ℂ → ℂ := fun w y => (f y : ℂ) / (w - y)
  let bound : ℂ → ℝ := fun y => (1 / R) * ‖f y‖
  have hFmeas (w : ℂ) :
      AEStronglyMeasurable (F w) (volume.restrict (T_R R)) := by
    apply Measurable.aestronglyMeasurable
    exact (Complex.measurable_ofReal.comp hf_cont.measurable).mul
      (Complex.measurable_log.comp
        (measurable_const.sub (measurable_const.div measurable_id)))
  have hF'meas :
      AEStronglyMeasurable (F' z) (volume.restrict (T_R R)) := by
    apply Measurable.aestronglyMeasurable
    exact (Complex.measurable_ofReal.comp hf_cont.measurable).div
      (measurable_const.sub measurable_id)
  have hbound :
      ∀ᵐ y ∂volume.restrict (T_R R),
        ∀ w ∈ Metric.ball (0 : ℂ) R, ‖F' w y‖ ≤ bound y := by
    filter_upwards [ae_restrict_mem (measurableSet_T_R R)] with y hy w hw
    have hw' : ‖w‖ < R := by simpa using hw
    have hd := (tail_geometry hR hw' hy).2.2
    dsimp [F', bound]
    rw [norm_div, Complex.norm_real, ← Real.norm_eq_abs]
    calc
      ‖f y‖ / ‖w - y‖ ≤ ‖f y‖ / R :=
        div_le_div_of_nonneg_left (norm_nonneg _) hR hd.le
      _ = (1 / R) * ‖f y‖ := by ring
  have hdiff :
      ∀ᵐ y ∂volume.restrict (T_R R),
        ∀ w ∈ Metric.ball (0 : ℂ) R,
          HasDerivAt (fun v => F v y) (F' w y) w := by
    filter_upwards [ae_restrict_mem (measurableSet_T_R R)] with y hy w hw
    exact tail_integrand_hasDerivAt hR f (by simpa using hw) hy
  have hbint : Integrable bound (volume.restrict (T_R R)) :=
    (hf_int.norm.restrict).const_mul (1 / R)
  have hzball : z ∈ Metric.ball (0 : ℂ) R := by simpa using hz
  have result := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.isOpen_ball.mem_nhds hzball)
    (Filter.Eventually.of_forall hFmeas)
    (integrable_log_tail hR hf_cont hf_int hz)
    hF'meas hbound hbint hdiff
  exact result.2

theorem differentiableOn_log_tail
    {R : ℝ} (hR : 0 < R) {f : ℂ → ℝ}
    (hf_cont : Continuous f) (hf_int : Integrable f) :
    DifferentiableOn ℂ (L f R) (Metric.ball (0 : ℂ) R) := by
  intro z hz
  exact (hasDerivAt_log_tail hR hf_cont hf_int
    (by simpa using hz)).differentiableAt.differentiableWithinAt

end RadialPower.ReversePohozaev
