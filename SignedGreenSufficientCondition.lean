import SignedGreenTestConvergence
import SignedGreenCompactOscillation

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology BigOperators

namespace RadialPower.SignedGreen

/-- The sufficient signed-concentration criterion from Lemma 3.2, expressed
using the actual integrals on the original domain. Compactness, total variation,
moving-core tightness and cancellation in one fixed disjoint family imply
convergence against every continuous test on the closed domain. -/
theorem continuous_tests_of_absolute_tightness
    {X I : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [Fintype I]
    (μ : Measure X) {Ω : Set X} (hΩ : MeasurableSet Ω)
    (hcompact : IsCompact (closure Ω))
    (f : ℕ → X → ℝ) (ξ : I → X) (ξn : I → ℕ → X) (δ : I → ℕ → ℝ)
    {C r₀ : ℝ} (hr₀ : 0 < r₀)
    (hinside : ∀ i, Metric.ball (ξ i) r₀ ⊆ Ω)
    (hdisjoint : Pairwise (Disjoint on (fun i => Metric.ball (ξ i) r₀)))
    (hf : ∀ n, IntegrableOn (f n) Ω μ)
    (hC : ∀ n, (∫ x in Ω, |f n x| ∂μ) ≤ C)
    (hξ : ∀ i, Tendsto (ξn i) atTop (𝓝 (ξ i)))
    (hδ : ∀ i, Tendsto (δ i) atTop (𝓝 0))
    (htight : Tendsto (fun R : ℝ => Filter.limsup
      (fun n => ∫ x in Ω \ ⋃ i, Metric.ball (ξn i n) (R * δ i n),
        |f n x| ∂μ) atTop) atTop (𝓝 0))
    (hmass : ∀ i, Tendsto (fun n => ∫ x in Metric.ball (ξ i) r₀,
      f n x ∂μ) atTop (𝓝 0)) :
    ∀ ψ : X → ℝ, ContinuousOn ψ (closure Ω) →
      (∀ n, IntegrableOn (fun x => ψ x * f n x) Ω μ) ∧
      Tendsto (fun n => ∫ x in Ω, ψ x * f n x ∂μ) atTop (𝓝 0) := by
  intro ψ hψ
  let ν : Measure X := μ.restrict Ω
  have htailEq (R : ℝ) (n : ℕ) :
      (∫ x in (⋃ i, Metric.ball (ξn i n) (R * δ i n))ᶜ, |f n x| ∂ν) =
      ∫ x in Ω \ ⋃ i, Metric.ball (ξn i n) (R * δ i n), |f n x| ∂μ := by
    dsimp [ν]
    rw [Measure.restrict_restrict (MeasurableSet.iUnion (fun _ => measurableSet_ball)).compl]
    have hset : (⋃ i, Metric.ball (ξn i n) (R * δ i n))ᶜ ∩ Ω =
        Ω \ ⋃ i, Metric.ball (ξn i n) (R * δ i n) := by
      ext x
      exact and_comm
    rw [hset]
  have htight' : Tendsto (fun R : ℝ => Filter.limsup
      (fun n => ∫ x in (⋃ i, Metric.ball (ξn i n) (R * δ i n))ᶜ,
        |f n x| ∂ν) atTop) atTop (𝓝 0) := by
    simpa only [htailEq] using htight
  have htail (r : ℝ) (hr : 0 < r) :=
    fixed_exterior_mass_tendsto_zero ν f ξ ξn δ hf hC hξ hδ htight' hr
  have hm (i : I) : Tendsto (fun n => ∫ x in Metric.ball (ξ i) r₀,
      f n x ∂ν) atTop (𝓝 0) := by
    simpa only [ν, Measure.restrict_restrict_of_subset (hinside i)] using hmass i
  obtain ⟨⟨B, hB, hψB⟩, hosc⟩ := compact_test_bounds_and_oscillation hcompact ψ hψ ξ hr₀
    (fun i => (hinside i).trans subset_closure)
  have hψm : AEStronglyMeasurable ψ ν :=
    (hψ.mono subset_closure).aestronglyMeasurable hΩ
  have hb : ∀ᵐ x ∂ν, |ψ x| ≤ B := by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    exact hψB x (subset_closure hx)
  exact test_integral_tendsto_zero ν f ξ ψ hB.le hf hC hψm hb hdisjoint hm htail hosc

end RadialPower.SignedGreen
