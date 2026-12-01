import SignedGreenFixedTail

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology

namespace RadialPower.SignedGreen

/-- Shrinking disjoint cores only changes each signed core integral by at most
the absolute mass outside the union of the smaller cores. -/
theorem core_mass_difference_le_exterior {X I : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (s t : I → Set X)
    (hf : Integrable f μ) (hs : ∀ i, MeasurableSet (s i))
    (hst : ∀ i, s i ⊆ t i) (hd : Pairwise (Disjoint on t)) (i : I) :
    |(∫ x in t i, f x ∂μ) - (∫ x in s i, f x ∂μ)| ≤
      ∫ x in (⋃ j, s j)ᶜ, |f x| ∂μ := by
  rw [← setIntegral_sdiff (hs i) hf.integrableOn (hst i)]
  refine abs_integral_le_integral_abs.trans ?_
  apply setIntegral_mono_set (by simpa only [Real.norm_eq_abs] using hf.norm.integrableOn)
    (Eventually.of_forall fun x => abs_nonneg (f x))
  refine Eventually.of_forall ?_
  intro x hx hj
  obtain ⟨j, hj⟩ := mem_iUnion.1 hj
  by_cases hij : i = j
  · subst j
    exact hx.2 hj
  · exact Set.disjoint_left.1 (hd hij) hx.1 (hst j hj)

/-- Cancellation on one fixed family of disjoint large cores transfers to
smaller cores once the absolute exterior mass tends to zero. -/
theorem smaller_core_mass_tendsto_zero {X I : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : ℕ → X → ℝ) (s t : I → Set X)
    (hf : ∀ n, Integrable (f n) μ) (hs : ∀ i, MeasurableSet (s i))
    (hst : ∀ i, s i ⊆ t i) (hd : Pairwise (Disjoint on t))
    (ht : ∀ i, Tendsto (fun n => ∫ x in t i, f n x ∂μ) atTop (𝓝 0))
    (he : Tendsto (fun n => ∫ x in (⋃ j, s j)ᶜ, |f n x| ∂μ) atTop (𝓝 0))
    (i : I) :
    Tendsto (fun n => ∫ x in s i, f n x ∂μ) atTop (𝓝 0) := by
  have hdif : Tendsto (fun n => (∫ x in t i, f n x ∂μ) -
      (∫ x in s i, f n x ∂μ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) he
    simpa only [Real.norm_eq_abs] using
      core_mass_difference_le_exterior μ (f n) s t (hf n) hs hst hd i
  have h := (ht i).sub hdif
  simpa only [sub_sub_cancel, sub_self] using h

end RadialPower.SignedGreen
