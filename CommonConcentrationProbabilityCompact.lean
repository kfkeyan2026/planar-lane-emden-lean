import NormalizedBoundaryClosureProbability
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Sequences

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.CommonConcentration

/-- Genuine compactness and metrizability of the weak probability topology
give a convergent subsequence; no weak-limit existence is assumed. -/
theorem compact_probability_subsequence {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (μ : ℕ → ProbabilityMeasure X) :
    ∃ ν : ProbabilityMeasure X, ∃ k : ℕ → ℕ,
      StrictMono k ∧ Tendsto (μ ∘ k) atTop (𝓝 ν) :=
  CompactSpace.tendsto_subseq μ

/-- The same statement applies to every prescribed subsequence on the actual
compact domain closure. -/
theorem domain_probability_further_subsequence (D : Domain)
    (μ : ℕ → ProbabilityMeasure (closure D.region))
    (j : ℕ → ℕ) (hj : StrictMono j) :
    ∃ ν : ProbabilityMeasure (closure D.region), ∃ k : ℕ → ℕ,
      StrictMono k ∧ StrictMono (j ∘ k) ∧ Tendsto (μ ∘ j ∘ k) atTop (𝓝 ν) := by
  let : CompactSpace (closure D.region) := isCompact_iff_compactSpace.mp D.compact
  obtain ⟨ν,k,hk,hlim⟩ := compact_probability_subsequence (μ ∘ j)
  exact ⟨ν,k,hk,hj.comp hk,hlim⟩

end PlanarPDE.CommonConcentration
