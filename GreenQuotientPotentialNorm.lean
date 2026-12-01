import GreenQuotientYoungNorm
import GreenQuotientKernelNorm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal
namespace PlanarPDE.GreenQuotient

theorem logarithmic_potential_norm_bound {Ω : Set Plane} (hΩ : MeasurableSet Ω)
    {D r h s : ℝ} (hD : 0 < D) (hr : 0 < r) (hh : 0 < h) (hs : 1 < s)
    (hrs : r < s) (hhs : h < s) (hexp : 1+1/s = 1/r+1/h)
    (hdiam : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x-y‖ < D)
    {f u : Plane → ℝ} (hf : Measurable f)
    (hfr : MemLp f (ENNReal.ofReal r) (volume.restrict Ω))
    (hu : AEStronglyMeasurable u (volume.restrict Ω))
    (hbound : ∀ x ∈ Ω, |u x| ≤
      ∫ y in Ω, (Real.log (D/‖x-y‖)/(2*Real.pi))*|f y|) :
    MemLp u (ENNReal.ofReal s) (volume.restrict Ω) ∧
      lpNorm u (ENNReal.ofReal s) (volume.restrict Ω) ≤
        ((Real.pi*D^2*Real.Gamma (h+1))^(1/h)/(4*Real.pi)) *
          lpNorm f (ENNReal.ofReal r) (volume.restrict Ω) := by
  let F := Ω.indicator (fun y => ‖f y‖)
  have hFm : Measurable F := hf.norm.indicator hΩ
  have hFr : MemLp F (ENNReal.ofReal r) volume :=
    (memLp_indicator_iff_restrict hΩ).mpr hfr.norm
  let C := fun x : Plane => ∫ y, F y*logKernel D (x-y)
  have hC := young_memLp hFm (logKernel_measurable D) hr hh hs hrs hhs hexp hFr
    (logKernel_memLp hD hh)
  have hceq (x : Plane) (hx : x ∈ Ω) : C x =
      ∫ y in Ω, (Real.log (D/‖x-y‖)/(2*Real.pi))*|f y| := by
    have heq : (fun y => F y*logKernel D (x-y)) =
        Ω.indicator (fun y => ‖f y‖*logKernel D (x-y)) := by
      funext y
      by_cases hy : y ∈ Ω
      · simp only [F, indicator_of_mem hy]
      · simp only [F, indicator_of_notMem hy, zero_mul]
    change (∫ y, F y*logKernel D (x-y)) = _
    rw [heq, integral_indicator hΩ]
    apply setIntegral_congr_fun hΩ
    intro y hy
    have hmem : x-y ∈ ball (0 : Plane) D := mem_ball_zero_iff.mpr (hdiam x hx y hy)
    simp only [logKernel, indicator_of_mem hmem, Real.norm_eq_abs]
    ring
  have he : eLpNorm u (ENNReal.ofReal s) (volume.restrict Ω) ≤
      eLpNorm C (ENNReal.ofReal s) volume := by
    apply le_trans (b := eLpNorm C (ENNReal.ofReal s) (volume.restrict Ω)) ?_
      (eLpNorm_mono_measure C Measure.restrict_le_self)
    apply eLpNorm_mono_ae
    filter_upwards [ae_restrict_mem hΩ] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hbound x hx).trans ((hceq x hx) ▸ le_abs_self (C x))
  have huLp : MemLp u (ENNReal.ofReal s) (volume.restrict Ω) :=
    ⟨hu, he.trans_lt hC.2⟩
  refine ⟨huLp, ?_⟩
  have her := ENNReal.toReal_mono hC.eLpNorm_ne_top he
  rw [toReal_eLpNorm hu, toReal_eLpNorm hC.aestronglyMeasurable] at her
  have hy := young_lpNorm hFm (logKernel_measurable D) hr hh hs hrs hhs hexp hFr
    (logKernel_memLp hD hh)
  have hFNorm : lpNorm F (ENNReal.ofReal r) volume =
      lpNorm f (ENNReal.ofReal r) (volume.restrict Ω) := by
    rw [← toReal_eLpNorm hFr.aestronglyMeasurable,
      ← toReal_eLpNorm hfr.aestronglyMeasurable]
    dsimp only [F]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hΩ, eLpNorm_norm]
  rw [hFNorm, logKernel_lpNorm hD hh, mul_comm] at hy
  exact her.trans hy

end PlanarPDE.GreenQuotient
