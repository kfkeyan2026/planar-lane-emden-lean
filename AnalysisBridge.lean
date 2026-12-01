import MassTightness
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
Analytic bridge for the abstract mass theorem.
This file proves actual Bochner integral convergence on each ball from
measurability, a local integrable majorant, and almost-everywhere source
convergence. It also proves exhaustion of the whole integral by balls.
It does not yet derive source convergence/majorants from normalized PDE
profiles and varying real powers; those hypotheses remain explicit.
-/

open Filter MeasureTheory
open scoped Topology

namespace PlanarMass

lemma seqConverges_of_tendsto {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto f atTop (𝓝 a)) : SeqConverges f a := by
  simpa only [SeqConverges, Real.dist_eq] using (Metric.tendsto_atTop.mp h)

lemma radiusConverges_of_tendsto {f : ℝ → ℝ} {a : ℝ}
    (h : Tendsto f atTop (𝓝 a)) : RadiusConverges f a := by
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp h ε hε
  refine ⟨max R₀ 0, le_max_right _ _, ?_⟩
  intro R hR
  simpa only [Real.dist_eq] using hR₀ R (le_trans (le_max_left _ _) hR)

section MetricMeasure
variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} {o : X}

/-- Actual ball integrals converge by dominated convergence. -/
theorem local_source_integral_convergence
    {F : ℕ → X → ℝ} {f bound : X → ℝ} {R : ℝ}
    (hFm : ∀ n, AEStronglyMeasurable (F n) (μ.restrict (Metric.ball o R)))
    (hbound : Integrable bound (μ.restrict (Metric.ball o R)))
    (hdom : ∀ n, ∀ᵐ x ∂μ.restrict (Metric.ball o R), ‖F n x‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂μ.restrict (Metric.ball o R),
      Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    SeqConverges (fun n => ∫ x in Metric.ball o R, F n x ∂μ)
      (∫ x in Metric.ball o R, f x ∂μ) := by
  exact seqConverges_of_tendsto
    (tendsto_integral_of_dominated_convergence bound hFm hbound hdom hlim)

/-- Actual integrals of an integrable source exhaust the whole-space mass. -/
theorem integral_ball_exhaustion {f : X → ℝ} (hf : Integrable f μ) :
    RadiusConverges (fun R => ∫ x in Metric.ball o R, f x ∂μ)
      (∫ x, f x ∂μ) := by
  apply radiusConverges_of_tendsto
  exact (aecover_ball (μ := μ) (x := o) (tendsto_id : Tendsto (fun R : ℝ => R)
    atTop atTop)).integral_tendsto_of_countably_generated hf

/-- The mass deficit is the integral of the source outside the inner ball. -/
theorem tail_integral_eq_mass_deficit {f : X → ℝ} {R : ℝ}
    (hf : Integrable f μ) :
    (∫ x in (Metric.ball o R)ᶜ, f x ∂μ) =
      (∫ x, f x ∂μ) - (∫ x in Metric.ball o R, f x ∂μ) := by
  have h := integral_add_compl (μ := μ) (s := Metric.ball o R) Metric.isOpen_ball.measurableSet hf
  linarith

/-- The no-additional-mass conclusion for genuine integral sources.

The varying sources are globally integrable, nonnegative, and converge
almost everywhere. On every fixed ball a common integrable majorant is
provided. The limiting sources are integrable. The theorem derives all
ball limits, mass inequalities, exhaustion, and the actual tail-integral
statement; none of these are supplied as assumptions here.
-/
theorem integrated_pohozaev_no_additional_mass_and_tightness
    {F G : ℕ → X → ℝ} {f g : X → ℝ} {A B : ℝ}
    (hFi : ∀ n, Integrable (F n) μ) (hGi : ∀ n, Integrable (G n) μ)
    (hFn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ F n x) (hGn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ G n x)
    (hfi : Integrable f μ) (hgi : Integrable g μ)
    (hFlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hGlim : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (g x)))
    (hFD : ∀ R : ℝ, 0 ≤ R → ∃ bound : X → ℝ,
      Integrable bound (μ.restrict (Metric.ball o R)) ∧
      ∀ n, ∀ᵐ x ∂μ.restrict (Metric.ball o R), ‖F n x‖ ≤ bound x)
    (hGD : ∀ R : ℝ, 0 ≤ R → ∃ bound : X → ℝ,
      Integrable bound (μ.restrict (Metric.ball o R)) ∧
      ∀ n, ∀ᵐ x ∂μ.restrict (Metric.ball o R), ‖G n x‖ ≤ bound x)
    (htF : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 A))
    (htG : Tendsto (fun n => ∫ x, G n x ∂μ) atTop (𝓝 B))
    (ha : 2 < ∫ x, f x ∂μ) (hb : 2 < ∫ x, g x ∂μ)
    (hab : (∫ x, f x ∂μ) * (∫ x, g x ∂μ) =
      2 * ((∫ x, f x ∂μ) + (∫ x, g x ∂μ)))
    (hAB : A * B ≤ 2 * (A + B)) :
    A = (∫ x, f x ∂μ) ∧ B = (∫ x, g x ∂μ) ∧
      ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 ≤ R₀ ∧
        ∀ R : ℝ, R₀ ≤ R → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          (∫ x in (Metric.ball o R)ᶜ, F n x ∂μ) +
          (∫ x in (Metric.ball o R)ᶜ, G n x ∂μ) < ε := by
  have hlF : ∀ R, 0 ≤ R → SeqConverges
      (fun n => ∫ x in Metric.ball o R, F n x ∂μ)
      (∫ x in Metric.ball o R, f x ∂μ) := by
    intro R hR
    obtain ⟨bound, hbi, hbd⟩ := hFD R hR
    exact local_source_integral_convergence
      (fun n => (hFi n).aestronglyMeasurable.restrict) hbi hbd
      (ae_restrict_of_ae hFlim)
  have hlG : ∀ R, 0 ≤ R → SeqConverges
      (fun n => ∫ x in Metric.ball o R, G n x ∂μ)
      (∫ x in Metric.ball o R, g x ∂μ) := by
    intro R hR
    obtain ⟨bound, hbi, hbd⟩ := hGD R hR
    exact local_source_integral_convergence
      (fun n => (hGi n).aestronglyMeasurable.restrict) hbi hbd
      (ae_restrict_of_ae hGlim)
  have hballF : ∀ n R, 0 ≤ R →
      0 ≤ (∫ x in Metric.ball o R, F n x ∂μ) ∧
      (∫ x in Metric.ball o R, F n x ∂μ) ≤ ∫ x, F n x ∂μ := by
    intro n R _
    exact ⟨setIntegral_nonneg_of_ae (hFn n), setIntegral_le_integral (hFi n) (hFn n)⟩
  have hballG : ∀ n R, 0 ≤ R →
      0 ≤ (∫ x in Metric.ball o R, G n x ∂μ) ∧
      (∫ x in Metric.ball o R, G n x ∂μ) ≤ ∫ x, G n x ∂μ := by
    intro n R _
    exact ⟨setIntegral_nonneg_of_ae (hGn n), setIntegral_le_integral (hGi n) (hGn n)⟩
  obtain ⟨hA, hB, htight⟩ := pohozaev_no_additional_mass_and_tightness
    ha hb hab hAB (seqConverges_of_tendsto htF) (seqConverges_of_tendsto htG)
    hlF hlG (integral_ball_exhaustion hfi) (integral_ball_exhaustion hgi)
    hballF hballG
  refine ⟨hA, hB, ?_⟩
  intro ε hε
  obtain ⟨R₀, hR₀, hR⟩ := htight ε hε
  refine ⟨R₀, hR₀, ?_⟩
  intro R hRlarge
  obtain ⟨N, hN⟩ := hR R hRlarge
  refine ⟨N, ?_⟩
  intro n hn
  rw [tail_integral_eq_mass_deficit (hFi n), tail_integral_eq_mass_deficit (hGi n)]
  exact (hN n hn).2.2

end MetricMeasure

#print axioms seqConverges_of_tendsto
#print axioms radiusConverges_of_tendsto
#print axioms local_source_integral_convergence
#print axioms integral_ball_exhaustion
#print axioms tail_integral_eq_mass_deficit
#print axioms integrated_pohozaev_no_additional_mass_and_tightness

end PlanarMass

