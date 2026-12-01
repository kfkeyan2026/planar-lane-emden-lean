import CommonConcentrationLogLocalization

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal
namespace PlanarPDE.CommonConcentration
open GreenQuotient

/-- Localized Young inequality with the exact global logarithmic-kernel norm.
The near source keeps its own Lr mass; all far sources contribute only a
bounded multiple of their L1 mass. Both pieces come from the actual integral. -/
theorem localized_logarithmic_potential_lpNorm
    {Ω A S : Set Plane} (hΩ : MeasurableSet Ω) (hA : MeasurableSet A)
    (hS : MeasurableSet S) (hSfin : volume S ≠ ∞)
    {D ρ r h s : ℝ} (hD : 0 < D) (hρ : 0 < ρ)
    (hr : 0 < r) (hh : 0 < h) (hs : 1 < s)
    (hrs : r < s) (hhs : h < s) (hexp : 1+1/s = 1/r+1/h)
    {f u : Plane → ℝ} (hfm : Measurable f)
    (hf : IntegrableOn f Ω) (hf0 : ∀ y ∈ Ω, 0 ≤ f y)
    (hfr : MemLp f (ENNReal.ofReal r) (volume.restrict Ω))
    (hu : AEStronglyMeasurable u (volume.restrict S))
    (hfar : ∀ x ∈ S, ∀ y ∈ Ω \ A, ρ ≤ ‖x-y‖)
    (hk : ∀ x ∈ S, IntegrableOn (fun y => f y*logKernel D (x-y)) Ω)
    (hbound : ∀ x ∈ S, |u x| ≤ ∫ y in Ω, f y*logKernel D (x-y)) :
    MemLp u (ENNReal.ofReal s) (volume.restrict S) ∧
      lpNorm u (ENNReal.ofReal s) (volume.restrict S) ≤
        lpNorm (logKernel D) (ENNReal.ofReal h) volume *
          lpNorm f (ENNReal.ofReal r) (volume.restrict (Ω ∩ A)) +
        ((max (Real.log (D/ρ)) 0 / (2*Real.pi)) * (∫ y in Ω, f y)) *
          (volume.real S)^(1/s) := by
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hSfin
  let F := (Ω ∩ A).indicator f
  let C : Plane → ℝ := fun x => ∫ y, F y*logKernel D (x-y)
  let b := (max (Real.log (D/ρ)) 0 / (2*Real.pi)) * (∫ y in Ω, f y)
  have hs0 : 0 < s := by linarith
  have hb : 0 ≤ b := by
    apply mul_nonneg (div_nonneg (le_max_right _ _) (by positivity))
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem hΩ] with y hy
    exact hf0 y hy
  have hFn : MemLp f (ENNReal.ofReal r) (volume.restrict (Ω ∩ A)) :=
    hfr.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hFm : Measurable F := hfm.indicator (hΩ.inter hA)
  have hFr : MemLp F (ENNReal.ofReal r) volume :=
    (memLp_indicator_iff_restrict (hΩ.inter hA)).mpr hFn
  have hC : MemLp C (ENNReal.ofReal s) volume :=
    young_memLp hFm (logKernel_measurable D) hr hh hs hrs hhs hexp hFr (logKernel_memLp hD hh)
  have hCs : MemLp C (ENNReal.ofReal s) (volume.restrict S) :=
    hC.mono_measure Measure.restrict_le_self
  have hconst : MemLp (fun _ : Plane => b) (ENNReal.ofReal s) (volume.restrict S) := memLp_const b
  have hplus : MemLp (fun x => C x+b) (ENNReal.ofReal s) (volume.restrict S) := by
    convert! hCs.add hconst using 1
  have hpoint : ∀ᵐ x ∂volume.restrict S, ‖u x‖ ≤ C x+b := by
    filter_upwards [ae_restrict_mem hS] with x hx
    exact (hbound x hx).trans
      (logarithmic_potential_split_le hΩ hA hD hρ hf hf0 (hfar x hx) (hk x hx))
  have huLp : MemLp u (ENNReal.ofReal s) (volume.restrict S) := hplus.mono' hu hpoint
  have hnormle : lpNorm u (ENNReal.ofReal s) (volume.restrict S) ≤
      lpNorm (fun x => C x+b) (ENNReal.ofReal s) (volume.restrict S) := by
    have hnormpoint : ∀ᵐ x ∂volume.restrict S, ‖u x‖ ≤ ‖C x+b‖ := by
      simpa only [Real.norm_eq_abs] using hpoint.mono (fun x hx => hx.trans (le_abs_self _))
    have he := eLpNorm_mono_ae (p := ENNReal.ofReal s) hnormpoint
    have ht := ENNReal.toReal_mono hplus.eLpNorm_ne_top he
    simpa only [toReal_eLpNorm hu,toReal_eLpNorm hplus.aestronglyMeasurable] using ht
  have htriangle : lpNorm (fun x => C x+b) (ENNReal.ofReal s) (volume.restrict S) ≤
      lpNorm C (ENNReal.ofReal s) (volume.restrict S) +
        lpNorm (fun _ : Plane => b) (ENNReal.ofReal s) (volume.restrict S) := by
    convert! lpNorm_add_le hCs
      (g := fun _ => b) (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hs.le) using 1
  have hrestrict : lpNorm C (ENNReal.ofReal s) (volume.restrict S) ≤
      lpNorm C (ENNReal.ofReal s) volume := by
    have ht := ENNReal.toReal_mono hC.eLpNorm_ne_top
      (eLpNorm_mono_measure C (Measure.restrict_le_self (μ := volume) (s := S)))
    simpa only [toReal_eLpNorm hCs.aestronglyMeasurable,toReal_eLpNorm hC.aestronglyMeasurable] using ht
  have hFnorm : lpNorm F (ENNReal.ofReal r) volume =
      lpNorm f (ENNReal.ofReal r) (volume.restrict (Ω ∩ A)) := by
    rw [← toReal_eLpNorm hFr.aestronglyMeasurable,
      ← toReal_eLpNorm hFn.aestronglyMeasurable]
    exact congrArg ENNReal.toReal (eLpNorm_indicator_eq_eLpNorm_restrict (hΩ.inter hA))
  have hyoung := young_lpNorm hFm (logKernel_measurable D) hr hh hs hrs hhs hexp
    hFr (logKernel_memLp hD hh)
  rw [hFnorm,mul_comm] at hyoung
  have hcnorm : lpNorm (fun _ : Plane => b) (ENNReal.ofReal s) (volume.restrict S) =
      b*(volume.real S)^(1/s) := by
    rw [lpNorm_const' (ENNReal.ofReal_pos.mpr hs0).ne' ENNReal.ofReal_ne_top]
    simp only [Real.norm_of_nonneg hb,ENNReal.toReal_ofReal hs0.le,Measure.real,
      Measure.restrict_apply_univ,one_div]
  refine ⟨huLp,?_⟩
  have ht := hnormle.trans htriangle
  rw [hcnorm] at ht
  have hnear := hrestrict.trans hyoung
  linarith

end PlanarPDE.CommonConcentration
