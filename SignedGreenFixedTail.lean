import SignedGreenTightness

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace RadialPower.SignedGreen

/-- The original double-limsup absolute tightness, moving centers and shrinking
scales imply vanishing absolute mass outside each fixed collection of balls.
Only genuine integrability and a total-variation bound are used. -/
theorem fixed_exterior_mass_tendsto_zero
    {X I : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [Finite I]
    (μ : Measure X) (f : ℕ → X → ℝ)
    (ξ : I → X) (ξn : I → ℕ → X) (δ : I → ℕ → ℝ) {C : ℝ}
    (hf : ∀ n, Integrable (f n) μ)
    (hC : ∀ n, (∫ x, |f n x| ∂μ) ≤ C)
    (hξ : ∀ i, Tendsto (ξn i) atTop (𝓝 (ξ i)))
    (hδ : ∀ i, Tendsto (δ i) atTop (𝓝 0))
    (ht : Tendsto (fun R : ℝ => Filter.limsup
      (fun n => ∫ x in (⋃ i, Metric.ball (ξn i n) (R * δ i n))ᶜ,
        |f n x| ∂μ) atTop) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => ∫ x in (⋃ i, Metric.ball (ξ i) r)ᶜ,
      |f n x| ∂μ) atTop (𝓝 0) := by
  refine tendsto_zero_of_limsup_tightness (C := C)
    (a := fun R n => ∫ x in (⋃ i, Metric.ball (ξn i n) (R * δ i n))ᶜ,
      |f n x| ∂μ) ?_ ht ?_ ?_
  · intro R _ n
    exact (setIntegral_le_integral ((hf n).norm) (Eventually.of_forall
      (fun x => norm_nonneg (f n x)))).trans (by simpa only [Real.norm_eq_abs] using hC n)
  · intro n
    exact integral_nonneg fun x => abs_nonneg _
  · intro R _
    filter_upwards [moving_cores_eventually_subset ξ ξn δ hξ hδ R hr] with n hn
    apply setIntegral_mono_set (by simpa only [Real.norm_eq_abs] using (hf n).norm.integrableOn)
      (Eventually.of_forall fun x => abs_nonneg (f n x))
    exact Eventually.of_forall (compl_subset_compl.mpr hn)

end RadialPower.SignedGreen
