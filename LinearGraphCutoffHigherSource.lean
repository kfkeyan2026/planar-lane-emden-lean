import LinearHigherWitnessRestriction
import ProjectionGraphCutoffFluxW12

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryRegularity ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem compactC1MultiplyWitness_atExponent {Ω : Set E} (hΩ : IsOpen Ω)
    {u η : E → ℝ} {p : ℝ≥0∞} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (hw : WitnessAtExponent p w) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) :
    WitnessAtExponent p (compactC1MultiplyWitness hΩ w hη hc) := by
  obtain ⟨C,hC⟩ := hη.continuous.bounded_above_of_compact_support hc
  have hb (x : E) : |η x| ≤ C := by simpa only [Real.norm_eq_abs] using hC x
  refine ⟨bounded_multiplier_memLp_any hη.continuous.aestronglyMeasurable
    (Eventually.of_forall hb) hw.1,?_⟩
  intro i
  have hd : Continuous (fun x => fderiv ℝ η x (EuclideanSpace.single i 1)) :=
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨D,hD⟩ := hd.bounded_above_of_compact_support (hc.fderiv_apply (𝕜 := ℝ) _)
  have hdb (x : E) : |fderiv ℝ η x (EuclideanSpace.single i 1)| ≤ D := by
    simpa only [Real.norm_eq_abs] using hD x
  exact (bounded_multiplier_memLp_any hη.continuous.aestronglyMeasurable
    (Eventually.of_forall hb) (hw.2 i)).add
      (bounded_multiplier_memLp_any hd.aestronglyMeasurable (Eventually.of_forall hdb) hw.1)

theorem h01ZeroWitness_atExponent {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} {p : ℝ≥0∞} (hu : DeGiorgi.MemH01 u Ω)
    (w : DeGiorgi.MemW1pWitness 2 u Ω) (hw : WitnessAtExponent p w) :
    WitnessAtExponent p (h01ZeroWitness hΩ hu w) := by
  have hi := (memLp_indicator_iff_restrict hΩ.measurableSet).mpr hw.1
  refine ⟨by simpa only [Measure.restrict_univ] using hi,?_⟩
  intro i
  have hg := (memLp_indicator_iff_restrict hΩ.measurableSet).mpr (hw.2 i)
  have he : Ω.indicator (fun x => w.weakGrad x i) =ᵐ[volume]
      (fun x => (h01ZeroWitness hΩ hu w).weakGrad x i) := by
    filter_upwards [] with x
    rw [h01ZeroWitness_gradient]
    by_cases hx : x ∈ Ω <;> simp [hx]
  simpa only [Measure.restrict_univ] using hg.ae_eq he

/-- The actual vector cutoff forcing has genuine W1,p components from
the original first-order higher integrability alone. -/
theorem graph_cutoffFlux_components_atExponent {Ω : Set E} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) {u η : E → ℝ} {p : ℝ≥0∞}
    (hu : DeGiorgi.MemH01 u Ω) (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (hw : WitnessAtExponent p w) (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η) (j : Fin 2) :
    ∃ wF : DeGiorgi.MemW1pWitness 2 (fun x => cutoffFlux Ω (graphCoefficientField χ) u η x j) univ,
      WitnessAtExponent p wF := by
  obtain ⟨hcoef,hcompact⟩ := graph_cutoff_coefficient_C1_compact hχ hη hc j
  let we := h01ZeroWitness hΩ hu w
  let wm := compactC1MultiplyWitness isOpen_univ we hcoef hcompact
  have hm := compactC1MultiplyWitness_atExponent isOpen_univ we
    (h01ZeroWitness_atExponent hΩ hu w hw) hcoef hcompact
  have he : (fun x => (graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) j * Ω.indicator u x)
      =ᵐ[volume.restrict univ] (fun x => cutoffFlux Ω (graphCoefficientField χ) u η x j) := by
    filter_upwards [] with x
    simp only [cutoffFlux,PiLp.smul_apply,smul_eq_mul]
    ring
  refine ⟨sobolevRepresentativeWitness wm he,?_⟩
  exact ⟨hm.1.ae_eq he,hm.2⟩

/-- The literal scalar cutoff source lies in the higher exponent whenever
the original source and genuine first derivatives do. -/
theorem graph_cutoffForcing_memLp {Ω : Set E} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) {η f : E → ℝ} {G : E → E} {p : ℝ≥0∞}
    (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η)
    (hf : MemLp f p (volume.restrict Ω))
    (hG : ∀ j : Fin 2, MemLp (fun x => G x j) p (volume.restrict Ω)) :
    MemLp (cutoffForcing Ω (graphCoefficientField χ) G f η) p volume := by
  obtain ⟨C,hC⟩ := hη.continuous.bounded_above_of_compact_support hc
  have hb (x : E) : |η x| ≤ C := by simpa only [Real.norm_eq_abs] using hC x
  have hscalar := bounded_multiplier_memLp_any hη.continuous.aestronglyMeasurable
    (Eventually.of_forall hb) ((memLp_indicator_iff_restrict hΩ.measurableSet).mpr hf)
  have hi (j : Fin 2) : MemLp
      (fun x => (graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) j * (Ω.indicator G x) j)
      p volume := by
    obtain ⟨hcoef,hcompact⟩ := graph_cutoff_coefficient_C1_compact hχ hη hc j
    obtain ⟨D,hD⟩ := hcoef.continuous.bounded_above_of_compact_support hcompact
    have hdb (x : E) : |(graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) j| ≤ D := by
      simpa only [Real.norm_eq_abs] using hD x
    have hg : MemLp (fun x => (Ω.indicator G x) j) p volume := by
      have hj := (memLp_indicator_iff_restrict hΩ.measurableSet).mpr (hG j)
      apply hj.ae_eq
      filter_upwards [] with x
      by_cases hx : x ∈ Ω <;> simp [hx]
    exact bounded_multiplier_memLp_any hcoef.continuous.aestronglyMeasurable
      (Eventually.of_forall hdb) hg
  have he : (fun x => η x*Ω.indicator f x -
      ((graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) 0 * (Ω.indicator G x) 0 +
       (graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) 1 * (Ω.indicator G x) 1)) =
      cutoffForcing Ω (graphCoefficientField χ) G f η := by
    funext x
    unfold cutoffForcing
    congr 1
    rw [coefficientPlane_inner]
    obtain ⟨h0,h1⟩ := graphCoefficientCLM_coordinates (deriv χ (x 0)) (Ω.indicator G x)
    obtain ⟨g0,g1⟩ := graphCoefficientCLM_coordinates (deriv χ (x 0)) (DeGiorgi.smoothGradField η x)
    simp only [graphCoefficientField,h0,h1,g0,g1]
    ring
  rw [← he]
  exact hscalar.sub ((hi 0).add (hi 1))

end RadialPower.ProjectedLinear
