import PlanarPDE
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal
set_option backward.isDefEq.respectTransparency false

namespace PlanarPDE

/-- A concentration criterion in Mathlib's genuine weak topology on probability measures.
The tail hypothesis is a measure-theoretic input; no PDE conclusion is asserted here. -/
theorem probability_tendsto_dirac_of_tail
    (μ : ℕ → ProbabilityMeasure Plane)
    (htail : ∀ ε > 0, Tendsto (fun n => (μ n : Measure Plane) (Metric.ball 0 ε)ᶜ)
      atTop (𝓝 0)) :
    Tendsto μ atTop (𝓝 (diracProba (0 : Plane))) := by
  apply MeasureTheory.tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  by_cases hzero : (0 : Plane) ∈ F
  · rw [diracProba_toMeasure_apply_of_mem hzero]
    exact limsup_le_of_le (by isBoundedDefault) (Filter.Eventually.of_forall
      (fun n => prob_le_one))
  · have hopen : Fᶜ ∈ 𝓝 (0 : Plane) := hF.isOpen_compl.mem_nhds hzero
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hopen
    have hsub : F ⊆ (Metric.ball (0 : Plane) ε)ᶜ := by
      intro x hx hxball
      exact hball hxball hx
    have hlim : Tendsto (fun n => (μ n : Measure Plane) F) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htail ε hε)
        (fun n => bot_le) (fun n => measure_mono hsub)
    rw [hlim.limsup_eq]
    exact bot_le


/-- Real-valued tail formulation of the same weak convergence criterion. -/
theorem probability_tendsto_dirac_of_real_tail
    (μ : ℕ → ProbabilityMeasure Plane)
    (htail : ∀ ε > 0, Tendsto (fun n => (μ n : Measure Plane).real (Metric.ball 0 ε)ᶜ)
      atTop (𝓝 0)) :
    Tendsto μ atTop (𝓝 (diracProba (0 : Plane))) := by
  apply probability_tendsto_dirac_of_tail μ
  intro ε hε
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (htail ε hε)
  have h' : Tendsto (fun n => ENNReal.ofReal ((μ n : Measure Plane).real (Metric.ball 0 ε)ᶜ))
      atTop (𝓝 0) := by convert! h using 1; simp
  convert h' using 1
  ext n
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

/-- The actual finite measure given by a real integrable density on the unit disk. -/
def diskDensityFinite (f : Plane → ℝ) (hi : IntegrableOn f (Metric.ball 0 1)) :
    FiniteMeasure Plane :=
  ⟨(volume.restrict (Metric.ball 0 1)).withDensity (fun x => ENNReal.ofReal (f x)),
    isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral⟩

/-- Probability normalization of the actual density measure, using Mathlib's normalize. -/
def diskDensityProbability (f : Plane → ℝ) (hi : IntegrableOn f (Metric.ball 0 1)) :
    ProbabilityMeasure Plane := (diskDensityFinite f hi).normalize

lemma diskDensityFinite_real_apply (f : Plane → ℝ)
    (hi : IntegrableOn f (Metric.ball 0 1))
    (hn : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Plane) 1), 0 ≤ f x)
    {S : Set Plane} (hS : MeasurableSet S) :
    ((diskDensityFinite f hi) : Measure Plane).real S =
      ∫ x in S, f x ∂volume.restrict (Metric.ball 0 1) := by
  change (((volume.restrict (Metric.ball 0 1)).withDensity
    (fun x => ENNReal.ofReal (f x))) S).toReal = _
  rw [withDensity_apply _ hS]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hn)
    hi.aestronglyMeasurable.restrict).symm

lemma diskDensityFinite_mass (f : Plane → ℝ)
    (hi : IntegrableOn f (Metric.ball 0 1))
    (hn : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Plane) 1), 0 ≤ f x) :
    ((diskDensityFinite f hi).mass : ℝ) = ∫ x in Metric.ball 0 1, f x := by
  have h := diskDensityFinite_real_apply f hi hn MeasurableSet.univ
  simpa only [FiniteMeasure.mass, FiniteMeasure.measureReal_eq_coe_coeFn, Measure.restrict_univ] using h

lemma diskDensityFinite_ne_zero (f : Plane → ℝ)
    (hi : IntegrableOn f (Metric.ball 0 1))
    (hn : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Plane) 1), 0 ≤ f x)
    (hm : 0 < ∫ x in Metric.ball 0 1, f x) : diskDensityFinite f hi ≠ 0 := by
  intro hz
  have h := diskDensityFinite_mass f hi hn
  rw [hz, FiniteMeasure.zero_mass, NNReal.coe_zero] at h
  linarith

lemma diskDensityProbability_real_apply (f : Plane → ℝ)
    (hi : IntegrableOn f (Metric.ball 0 1))
    (hn : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Plane) 1), 0 ≤ f x)
    (hm : 0 < ∫ x in Metric.ball 0 1, f x)
    {S : Set Plane} (hS : MeasurableSet S) :
    ((diskDensityProbability f hi) : Measure Plane).real S =
      (∫ x in S, f x ∂volume.restrict (Metric.ball 0 1)) /
        (∫ x in Metric.ball 0 1, f x) := by
  rw [ProbabilityMeasure.measureReal_eq_coe_coeFn]
  change (((diskDensityFinite f hi).normalize S : ℝ≥0) : ℝ) = _
  rw [FiniteMeasure.normalize_eq_of_nonzero _ (diskDensityFinite_ne_zero f hi hn hm),
    NNReal.coe_mul, NNReal.coe_inv, diskDensityFinite_mass f hi hn]
  rw [← FiniteMeasure.measureReal_eq_coe_coeFn,
    diskDensityFinite_real_apply f hi hn hS]
  exact inv_mul_eq_div _ _


lemma diskDensityProbability_real_tail (f : Plane → ℝ)
    (hi : IntegrableOn f (Metric.ball 0 1))
    (hn : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Plane) 1), 0 ≤ f x)
    (hm : 0 < ∫ x in Metric.ball 0 1, f x) (ε : ℝ) :
    ((diskDensityProbability f hi) : Measure Plane).real (Metric.ball 0 ε)ᶜ =
      (∫ x in Metric.ball 0 1 \ Metric.ball 0 ε, f x) /
        (∫ x in Metric.ball 0 1, f x) := by
  rw [diskDensityProbability_real_apply f hi hn hm Metric.isOpen_ball.measurableSet.compl,
    Measure.restrict_restrict Metric.isOpen_ball.measurableSet.compl]
  simp only [Set.sdiff_eq, Set.inter_comm]

/-- The normalized Lebesgue densities converge in the actual weak topology if their
normalized mass outside every central ball tends to zero. -/
theorem diskDensityProbability_tendsto_dirac
    (f : ℕ → Plane → ℝ) (hi : ∀ n, IntegrableOn (f n) (Metric.ball 0 1))
    (hn : ∀ n, ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Plane) 1), 0 ≤ f n x)
    (hm : ∀ n, 0 < ∫ x in Metric.ball 0 1, f n x)
    (htail : ∀ ε > 0, Tendsto (fun n =>
      (∫ x in Metric.ball 0 1 \ Metric.ball 0 ε, f n x) /
        (∫ x in Metric.ball 0 1, f n x)) atTop (𝓝 0)) :
    Tendsto (fun n => diskDensityProbability (f n) (hi n))
      atTop (𝓝 (diracProba (0 : Plane))) := by
  apply probability_tendsto_dirac_of_real_tail
  intro ε hε
  simpa only [diskDensityProbability_real_tail (f _) (hi _) (hn _) (hm _)] using htail ε hε


/-- For disk-supported densities it is enough to check radii strictly between zero and one. -/
theorem diskDensityProbability_tendsto_dirac_of_small_tail
    (f : ℕ → Plane → ℝ) (hi : ∀ n, IntegrableOn (f n) (Metric.ball 0 1))
    (hn : ∀ n, ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Plane) 1), 0 ≤ f n x)
    (hm : ∀ n, 0 < ∫ x in Metric.ball 0 1, f n x)
    (htail : ∀ ε, 0 < ε → ε < 1 → Tendsto (fun n =>
      (∫ x in Metric.ball 0 1 \ Metric.ball 0 ε, f n x) /
        (∫ x in Metric.ball 0 1, f n x)) atTop (𝓝 0)) :
    Tendsto (fun n => diskDensityProbability (f n) (hi n))
      atTop (𝓝 (diracProba (0 : Plane))) := by
  apply diskDensityProbability_tendsto_dirac f hi hn hm
  intro ε hε
  by_cases hε1 : ε < 1
  · exact htail ε hε hε1
  · have hs : Metric.ball (0 : Plane) 1 \ Metric.ball 0 ε = ∅ :=
      Set.sdiff_eq_empty.mpr (Metric.ball_subset_ball (le_of_not_gt hε1))
    simp only [hs, Measure.restrict_empty, integral_zero_measure, zero_div]
    exact tendsto_const_nhds

#print axioms probability_tendsto_dirac_of_tail
#print axioms probability_tendsto_dirac_of_real_tail
#print axioms diskDensityProbability_real_apply
#print axioms diskDensityProbability_real_tail
#print axioms diskDensityProbability_tendsto_dirac
#print axioms diskDensityProbability_tendsto_dirac_of_small_tail
end PlanarPDE

