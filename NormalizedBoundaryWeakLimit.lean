import NormalizedBoundaryComparisonDensity
import ProbabilityConcentration

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal

namespace PlanarPDE.NormalizedBoundary

/-- Portmanteau for the actual weak topology on probability measures,
applied to an open sublevel set. -/
theorem probability_sublevel_le_liminf
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {φ : X → ℝ} (hφ : Continuous φ)
    {μn : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hweak : Tendsto μn atTop (𝓝 μ)) (t : ℝ) :
    (μ : Measure X) {x | φ x < t} ≤
      atTop.liminf (fun n => (μn n : Measure X) {x | φ x < t}) := by
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak
    (isOpen_lt hφ continuous_const)

/-- A uniform real strip bound passes to the weak limit by Portmanteau. -/
theorem probability_sublevel_real_le_of_weak_limit
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {φ : X → ℝ} (hφ : Continuous φ)
    {μn : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hweak : Tendsto μn atTop (𝓝 μ))
    {C δ : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n t, 0 < t → t < δ →
      (μn n : Measure X).real {x | φ x < t} ≤ C * t)
    {t : ℝ} (ht : 0 < t) (htδ : t < δ) :
    (μ : Measure X).real {x | φ x < t} ≤ C * t := by
  have hn : ∀ n,
      (μn n : Measure X) {x | φ x < t} ≤ ENNReal.ofReal (C * t) := by
    intro n
    calc
      (μn n : Measure X) {x | φ x < t} =
          ENNReal.ofReal ((μn n : Measure X).real {x | φ x < t}) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (C * t) :=
        ENNReal.ofReal_le_ofReal (hbound n t ht htδ)
  have hliminf :
      atTop.liminf (fun n => (μn n : Measure X) {x | φ x < t}) ≤
        ENNReal.ofReal (C * t) :=
    Filter.liminf_le_of_frequently_le'
      (Filter.Eventually.of_forall hn).frequently
  have hmeasure :
      (μ : Measure X) {x | φ x < t} ≤ ENNReal.ofReal (C * t) :=
    (probability_sublevel_le_liminf hφ hweak t).trans hliminf
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeasure
  simpa only [measureReal_def,
    ENNReal.toReal_ofReal (mul_nonneg hC ht.le)] using hreal

/-- Uniform linear control of positive open sublevels forces the actual
weak limit to give zero mass to the zero level.

No sign assumption on `φ` is needed. -/
theorem probability_weak_limit_zero_level
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {φ : X → ℝ} (hφ : Continuous φ)
    {μn : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hweak : Tendsto μn atTop (𝓝 μ))
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hbound : ∀ n t, 0 < t → t < δ →
      (μn n : Measure X).real {x | φ x < t} ≤ C * t) :
    (μ : Measure X) {x | φ x = 0} = 0 := by
  have hzero_le :
      (μ : Measure X).real {x | φ x = 0} ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let t : ℝ := min (δ / 2) (ε / (C + 1))
    have hCp : 0 < C + 1 := by linarith
    have ht : 0 < t :=
      lt_min (by linarith) (div_pos hε hCp)
    have htδ : t < δ :=
      (min_le_left _ _).trans_lt (by linarith)
    have htε : t * (C + 1) ≤ ε :=
      (le_div_iff₀ hCp).mp (min_le_right _ _)
    have hsub : {x | φ x = 0} ⊆ {x | φ x < t} := by
      intro x hx
      change φ x < t
      rw [hx]
      exact ht
    have hmono :
        (μ : Measure X).real {x | φ x = 0} ≤
          (μ : Measure X).real {x | φ x < t} := by
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hstrip := probability_sublevel_real_le_of_weak_limit
      hφ hweak hC hbound ht htδ
    have hCt : C * t ≤ ε := by nlinarith
    simpa only [zero_add] using hmono.trans (hstrip.trans hCt)
  have hzero_real :
      (μ : Measure X).real {x | φ x = 0} = 0 :=
    le_antisymm hzero_le ENNReal.toReal_nonneg
  calc
    (μ : Measure X) {x | φ x = 0} =
        ENNReal.ofReal ((μ : Measure X).real {x | φ x = 0}) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ = 0 := by rw [hzero_real, ENNReal.ofReal_zero]

/-- The finite measure with a real integrable density on an arbitrary domain. -/
def domainDensityFinite (D : Domain) (f : Plane → ℝ)
    (hi : IntegrableOn f D.region) : FiniteMeasure Plane :=
  ⟨(volume.restrict D.region).withDensity (fun x => ENNReal.ofReal (f x)),
    isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral⟩

/-- Mathlib's actual probability normalization of the domain density. -/
def domainDensityProbability (D : Domain) (f : Plane → ℝ)
    (hi : IntegrableOn f D.region) : ProbabilityMeasure Plane :=
  (domainDensityFinite D f hi).normalize

lemma domainDensityFinite_real_apply (D : Domain) (f : Plane → ℝ)
    (hi : IntegrableOn f D.region)
    (hn : ∀ᵐ x ∂volume.restrict D.region, 0 ≤ f x)
    {S : Set Plane} (hS : MeasurableSet S) :
    ((domainDensityFinite D f hi) : Measure Plane).real S =
      ∫ x in S, f x ∂volume.restrict D.region := by
  change (((volume.restrict D.region).withDensity
    (fun x => ENNReal.ofReal (f x))) S).toReal = _
  rw [withDensity_apply _ hS]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hn)
    hi.aestronglyMeasurable.restrict).symm

lemma domainDensityFinite_mass (D : Domain) (f : Plane → ℝ)
    (hi : IntegrableOn f D.region)
    (hn : ∀ᵐ x ∂volume.restrict D.region, 0 ≤ f x) :
    ((domainDensityFinite D f hi).mass : ℝ) =
      ∫ x in D.region, f x := by
  have h := domainDensityFinite_real_apply D f hi hn MeasurableSet.univ
  simpa only [FiniteMeasure.mass, FiniteMeasure.measureReal_eq_coe_coeFn,
    Measure.restrict_univ] using h

lemma domainDensityFinite_ne_zero (D : Domain) (f : Plane → ℝ)
    (hi : IntegrableOn f D.region)
    (hn : ∀ᵐ x ∂volume.restrict D.region, 0 ≤ f x)
    (hm : 0 < ∫ x in D.region, f x) :
    domainDensityFinite D f hi ≠ 0 := by
  intro hz
  have h := domainDensityFinite_mass D f hi hn
  rw [hz, FiniteMeasure.zero_mass, NNReal.coe_zero] at h
  linarith

/-- Literal evaluation of the normalized raw density on `S ∩ D.region`. -/
lemma domainDensityProbability_real_apply (D : Domain) (f : Plane → ℝ)
    (hi : IntegrableOn f D.region)
    (hn : ∀ᵐ x ∂volume.restrict D.region, 0 ≤ f x)
    (hm : 0 < ∫ x in D.region, f x)
    {S : Set Plane} (hS : MeasurableSet S) :
    ((domainDensityProbability D f hi) : Measure Plane).real S =
      (∫ x in S ∩ D.region, f x) / (∫ x in D.region, f x) := by
  rw [ProbabilityMeasure.measureReal_eq_coe_coeFn]
  change (((domainDensityFinite D f hi).normalize S : ℝ≥0) : ℝ) = _
  rw [FiniteMeasure.normalize_eq_of_nonzero _
      (domainDensityFinite_ne_zero D f hi hn hm),
    NNReal.coe_mul, NNReal.coe_inv, domainDensityFinite_mass D f hi hn]
  rw [← FiniteMeasure.measureReal_eq_coe_coeFn,
    domainDensityFinite_real_apply D f hi hn hS,
    Measure.restrict_restrict hS]
  exact inv_mul_eq_div _ _

/-- The actual finite positive-real-power measure on an arbitrary domain. -/
def domainPowerFinite (D : Domain) (w : Plane → ℝ) (b : ℝ)
    (hi : IntegrableOn (fun x => (w x) ^ b) D.region) :
    FiniteMeasure Plane :=
  domainDensityFinite D (fun x => (w x) ^ b) hi

/-- The actual normalized positive-real-power probability measure. -/
def domainPowerProbability (D : Domain) (w : Plane → ℝ) (b : ℝ)
    (hi : IntegrableOn (fun x => (w x) ^ b) D.region) :
    ProbabilityMeasure Plane :=
  (domainPowerFinite D w b hi).normalize

/-- The integrability proof is supplied by continuity on the compact closure;
positivity in the interior makes the normalizing integral strictly positive. -/
theorem domainPowerProbability_real_apply (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region))
    (hpos : ∀ x ∈ D.region, 0 < w x)
    {b : ℝ} (hb : 0 < b)
    {S : Set Plane} (hS : MeasurableSet S) :
    ((domainPowerProbability D w b
      (domain_positive_power_integrable D hw hb)) : Measure Plane).real S =
      (∫ x in S ∩ D.region, (w x) ^ b) /
        (∫ x in D.region, (w x) ^ b) := by
  have hn : ∀ᵐ x ∂volume.restrict D.region, 0 ≤ (w x) ^ b :=
    (ae_restrict_mem D.isOpen.measurableSet).mono fun x hx =>
      (Real.rpow_pos_of_pos (hpos x hx) b).le
  exact domainDensityProbability_real_apply D (fun x => (w x) ^ b)
    (domain_positive_power_integrable D hw hb) hn
    (domain_positive_power_integral_pos D hw hpos hb) hS

/-- Total mass one follows from the actual `ProbabilityMeasure` construction. -/
theorem domainPowerProbability_univ (D : Domain) (w : Plane → ℝ) (b : ℝ)
    (hi : IntegrableOn (fun x => (w x) ^ b) D.region) :
    ((domainPowerProbability D w b hi) : Measure Plane) Set.univ = 1 := by
  exact measure_univ

end PlanarPDE.NormalizedBoundary
