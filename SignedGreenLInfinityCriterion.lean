import SignedGreenSufficientCondition

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology BigOperators ENNReal

namespace RadialPower.SignedGreen

/-- Original L-infinity sources on a compact closed domain satisfy the genuine
integrability required by the signed concentration criterion. In particular,
the paper's source hypothesis is not replaced by an assumed weak limit. -/
theorem continuous_tests_of_lInfinity_sources
    {X I : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [Fintype I]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {Ω : Set X} (hΩ : MeasurableSet Ω) (hcompact : IsCompact (closure Ω))
    (f : ℕ → X → ℝ) (ξ : I → X) (ξn : I → ℕ → X) (δ : I → ℕ → ℝ)
    {C r₀ : ℝ} (hr₀ : 0 < r₀)
    (hinside : ∀ i, Metric.ball (ξ i) r₀ ⊆ Ω)
    (hdisjoint : Pairwise (Disjoint on (fun i => Metric.ball (ξ i) r₀)))
    (hf : ∀ n, MemLp (f n) ∞ (μ.restrict Ω))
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
  have hfin : μ Ω < ∞ := (measure_mono subset_closure).trans_lt hcompact.measure_lt_top
  let : IsFiniteMeasure (μ.restrict Ω) := ⟨by simpa using hfin⟩
  exact continuous_tests_of_absolute_tightness μ hΩ hcompact f ξ ξn δ hr₀ hinside
    hdisjoint (fun n => MemLp.integrable le_top (hf n)) hC hξ hδ htight hmass

end RadialPower.SignedGreen
