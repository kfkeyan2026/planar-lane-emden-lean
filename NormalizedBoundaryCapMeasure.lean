import NormalizedBoundaryReflectionCap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ENNReal
namespace PlanarPDE.NormalizedBoundary

theorem unit_inner_level_volume_zero {e : Plane} (he : ‖e‖ = 1) (s : ℝ) :
    volume {x : Plane | ⟪e,x⟫_ℝ = s} = 0 := by
  let K : Submodule ℝ Plane := (innerSL ℝ e).toLinearMap.ker
  have hproper : K ≠ ⊤ := by
    intro h
    have hm : e ∈ K := h.symm ▸ Submodule.mem_top
    change ⟪e,e⟫_ℝ = 0 at hm
    simp [he] at hm
  have hzero := Measure.addHaar_submodule volume K hproper
  have hset : {x : Plane | ⟪e,x⟫_ℝ = s} =
      (fun x : Plane => x + (-s) • e) ⁻¹' (K : Set Plane) := by
    ext x
    change ⟪e,x⟫_ℝ = s ↔ ⟪e,x+(-s) • e⟫_ℝ = 0
    simp only [inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,
      he,one_pow,mul_one]
    constructor <;> intro h <;> linarith
  rw [hset,measure_preimage_add_right,hzero]

/-- A moving linear sublevel set has continuous area once its level sets
are null. Only the fixed set needs finite area. -/
theorem finite_sublevel_area_continuous {S : Set Plane} (hS : MeasurableSet S)
    (hfin : volume S ≠ ∞) (ell : Plane →L[ℝ] ℝ)
    (hnull : ∀s : ℝ,volume {x | ell x = s} = 0) :
    Continuous (fun s : ℝ => volume.real (S ∩ {x | ell x < s})) := by
  classical
  let A : ℝ → Set Plane := fun s => S ∩ {x | ell x < s}
  have hA (s : ℝ) : MeasurableSet (A s) :=
    hS.inter (isOpen_lt ell.continuous continuous_const).measurableSet
  rw [continuous_iff_continuousAt]
  intro s₀
  have hae : ∀ᵐ x ∂volume, ell x ≠ s₀ := by
    simpa only [ae_iff,not_not] using hnull s₀
  have hlim : ∀ᵐ x ∂volume,
      Tendsto (fun s : ℝ => (A s).indicator (fun _ : Plane => (1 : ℝ)) x)
        (𝓝 s₀) (𝓝 ((A s₀).indicator (fun _ : Plane => (1 : ℝ)) x)) := by
    filter_upwards [hae] with x hx
    rcases lt_or_gt_of_ne hx with hx | hx
    · apply tendsto_const_nhds.congr'
      filter_upwards [Ioi_mem_nhds hx] with s hs
      change ell x < s at hs
      simp only [indicator_apply,A,mem_inter_iff,mem_ofPred_eq]
      simp [hx,hs]
    · apply tendsto_const_nhds.congr'
      filter_upwards [Iio_mem_nhds hx] with s hs
      change s < ell x at hs
      simp only [indicator_apply,A,mem_inter_iff,mem_ofPred_eq]
      simp [not_lt.mpr hx.le,not_lt.mpr hs.le]
  have hint : Integrable (S.indicator (fun _ : Plane => (1 : ℝ))) volume :=
    (integrable_indicator_iff hS).mpr (integrableOn_const (C := (1 : ℝ)) hfin)
  have ht := tendsto_integral_filter_of_dominated_convergence
    (S.indicator (fun _ : Plane => (1 : ℝ)))
    (Filter.Eventually.of_forall (fun s =>
      (measurable_const.indicator (hA s)).aestronglyMeasurable))
    (Filter.Eventually.of_forall (fun s => ae_of_all volume (fun x => by
      by_cases hx : x ∈ S
      · simp only [indicator_of_mem hx]
        by_cases ha : x ∈ A s <;> simp [ha]
      · have ha : x ∉ A s := fun hh => hx hh.1
        simp [hx,ha]))) hint hlim
  have hval (s : ℝ) : (∫x, (A s).indicator (fun _ : Plane => (1 : ℝ)) x) =
      volume.real (A s) := by
    simpa only [smul_eq_mul,mul_one] using integral_indicator_const (1 : ℝ) (hA s)
  simpa only [ContinuousAt,hval,A] using ht

/-- The actual reflection cap with a fixed measurable set removed has continuous
area, with no regularity assumption on the boundary of either set. -/
theorem reflectionCap_sdiff_area_continuous {Ω K : Set Plane}
    (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞) (hK : MeasurableSet K)
    {e : Plane} (he : ‖e‖ = 1) :
    Continuous (fun s : ℝ => volume.real (reflectionCap Ω e s \ K)) := by
  have h := finite_sublevel_area_continuous (hΩ.diff hK)
    (ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)) (innerSL ℝ e)
    (unit_inner_level_volume_zero he)
  convert h using 1
  ext s
  congr 1
  ext x
  change (x ∈ Ω ∧ ⟪e,x⟫_ℝ < s) ∧ x ∉ K ↔
    (x ∈ Ω ∧ x ∉ K) ∧ ⟪e,x⟫_ℝ < s
  tauto

theorem reflectionCap_sdiff_area_eventually_lt {Ω K : Set Plane}
    (hΩ : MeasurableSet Ω) (hfin : volume Ω ≠ ∞) (hK : MeasurableSet K)
    {e : Plane} (he : ‖e‖ = 1) {s₀ a : ℝ}
    (ha : volume.real (reflectionCap Ω e s₀ \ K) < a) :
    ∀ᶠ s in 𝓝 s₀, volume.real (reflectionCap Ω e s \ K) < a :=
  (reflectionCap_sdiff_area_continuous hΩ hfin hK he).continuousAt
    (Iio_mem_nhds ha)

end PlanarPDE.NormalizedBoundary
