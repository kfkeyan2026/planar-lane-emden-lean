import ReversePohozaevLogTailHolomorphic
import ReversePohozaevRenormalizedPotential
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open DifferentialGeometry.Analysis
open InnerProductSpace

namespace RadialPower.ReversePohozaev

def renormalizedLogTail (f : ℂ → ℝ) (R : ℝ) (z : ℂ) : ℝ :=
  ∫ y in T_R R,
    f y * (Real.log ‖z - y‖ - Real.log (1 + ‖y‖))

def renormalizedLogTailConstant (f : ℂ → ℝ) (R : ℝ) : ℝ :=
  ∫ y in T_R R,
    f y * (Real.log ‖y‖ - Real.log (1 + ‖y‖))

theorem integrable_renormalized_log_tail
    {f : ℂ → ℝ} (hf_cont : Continuous f) (hf_int : Integrable f)
    (R : ℝ) (z : ℂ) :
    Integrable
      (fun y : ℂ =>
        f y * (Real.log ‖z - y‖ - Real.log (1 + ‖y‖)))
      (volume.restrict (T_R R)) :=
  (integrable_renormalized_log_kernel hf_cont hf_int z).restrict

theorem integrable_renormalized_log_tail_constant
    {f : ℂ → ℝ} (hf_cont : Continuous f) (hf_int : Integrable f)
    (R : ℝ) :
    Integrable
      (fun y : ℂ =>
        f y * (Real.log ‖y‖ - Real.log (1 + ‖y‖)))
      (volume.restrict (T_R R)) := by
  simpa only [zero_sub, norm_neg] using
    integrable_renormalized_log_tail hf_cont hf_int R (0 : ℂ)

private lemma renormalized_tail_kernel_identity
    {R : ℝ} (hR : 0 < R) {z y : ℂ}
    (hz : ‖z‖ < R) (hy : y ∈ T_R R) :
    Real.log ‖z - y‖ - Real.log (1 + ‖y‖) =
      (Complex.log (1 - z / y)).re +
        (Real.log ‖y‖ - Real.log (1 + ‖y‖)) := by
  change 2 * R < ‖y‖ at hy
  have hyn : 0 < ‖y‖ := by linarith
  have hy0 : y ≠ 0 := norm_pos_iff.mp hyn
  have hdist : 0 < ‖y - z‖ := by
    have h := norm_sub_norm_le y z
    linarith
  have hyz : y - z ≠ 0 := norm_pos_iff.mp hdist
  have hmul : (1 - z / y) * y = y - z := by
    field_simp [hy0]
  have hone : (1 : ℂ) - z / y ≠ 0 := by
    intro h
    apply hyz
    rw [← hmul, h, zero_mul]
  have hnorm :
      ‖z - y‖ = ‖1 - z / y‖ * ‖y‖ := by
    rw [norm_sub_rev z y, ← hmul, norm_mul]
  rw [hnorm, Real.log_mul (norm_ne_zero_iff.mpr hone) hyn.ne']
  rw [Complex.log_re]
  ring

theorem renormalizedLogTail_eq_re_log_tail_add_constant
    {R : ℝ} (hR : 0 < R) {f : ℂ → ℝ}
    (hf_cont : Continuous f) (hf_int : Integrable f)
    {z : ℂ} (hz : ‖z‖ < R) :
    renormalizedLogTail f R z =
      (L f R z).re + renormalizedLogTailConstant f R := by
  have hlog := integrable_log_tail hR hf_cont hf_int hz
  have hre :
      Integrable
        (fun y : ℂ =>
          ((f y : ℂ) * Complex.log (1 - z / y)).re)
        (volume.restrict (T_R R)) := by
    exact hlog.re
  have hc := integrable_renormalized_log_tail_constant hf_cont hf_int R
  have heq :
      (fun y : ℂ =>
        f y * (Real.log ‖z - y‖ - Real.log (1 + ‖y‖))) =ᵐ[
          volume.restrict (T_R R)]
      (fun y : ℂ =>
        ((f y : ℂ) * Complex.log (1 - z / y)).re +
          f y * (Real.log ‖y‖ - Real.log (1 + ‖y‖))) := by
    filter_upwards [ae_restrict_mem (measurableSet_T_R R)] with y hy
    rw [renormalized_tail_kernel_identity hR hz hy]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  unfold renormalizedLogTail renormalizedLogTailConstant L
  rw [integral_congr_ae heq, integral_add hre hc]
  congr 1
  exact integral_re hlog

theorem harmonicOnNhd_renormalized_log_tail
    {R : ℝ} (hR : 0 < R) {f : ℂ → ℝ}
    (hf_cont : Continuous f) (hf_int : Integrable f) :
    HarmonicOnNhd
      (fun z : ℂ =>
        ∫ y in T_R R,
          f y * (Real.log ‖z - y‖ - Real.log (1 + ‖y‖)))
      (Metric.ball (0 : ℂ) R) := by
  intro z hz
  have hd :=
    differentiableOn_log_tail hR hf_cont hf_int
  have ha : AnalyticAt ℂ (L f R) z := by
    exact hd.analyticAt (Metric.isOpen_ball.mem_nhds hz)
  have hh :
      HarmonicAt
        (fun w : ℂ =>
          (L f R w).re + renormalizedLogTailConstant f R) z :=
    ha.harmonicAt_re.add
      (harmonicAt_const (renormalizedLogTailConstant f R))
  have heq :
      (fun w : ℂ =>
        ∫ y in T_R R,
          f y * (Real.log ‖w - y‖ - Real.log (1 + ‖y‖))) =ᶠ[𝓝 z]
      (fun w : ℂ =>
        (L f R w).re + renormalizedLogTailConstant f R) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact renormalizedLogTail_eq_re_log_tail_add_constant
      hR hf_cont hf_int (by simpa using hw)
  exact (harmonicAt_congr_nhds heq).mpr hh

end RadialPower.ReversePohozaev
