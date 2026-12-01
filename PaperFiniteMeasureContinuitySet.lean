import Mathlib.MeasureTheory.Measure.Portmanteau

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration

/-- Weak finite-measure convergence gives convergence of masses of continuity
sets, including when the limiting total mass is zero. -/
theorem finite_weak_continuity_set {X : Type*} [Nonempty X] [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μn : ℕ → FiniteMeasure X} {μ : FiniteMeasure X}
    (hw : Tendsto μn atTop (𝓝 μ)) {S : Set X}
    (hz : (μ : Measure X) (frontier S)=0) :
    Tendsto (fun n => (μn n : Measure X).real S) atTop (𝓝 ((μ : Measure X).real S)) := by
  have hnn : Tendsto (fun n => μn n S) atTop (𝓝 (μ S)) := by
    by_cases hμ : μ=0
    · subst μ
      have hm := hw.mass
      change Tendsto (fun n => (μn n).mass) atTop (𝓝 0) at hm
      change Tendsto (fun n => μn n S) atTop (𝓝 0)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
        (fun _ => bot_le) (fun n => (μn n).apply_le_mass S)
    · have hn := FiniteMeasure.tendsto_normalize_of_tendsto hw hμ
      have hz' : μ (frontier S)=0 := by
        change ((μ : Measure X) (frontier S)).toNNReal=0
        rw [hz,ENNReal.toNNReal_zero]
      have hnormzero : μ.normalize (frontier S)=0 := by
        rw [μ.normalize_eq_of_nonzero hμ,hz',mul_zero]
      have hs := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hn hnormzero
      have ht := hw.mass.mul hs
      simpa only [←FiniteMeasure.self_eq_mass_mul_normalize] using ht
  exact NNReal.continuous_coe.continuousAt.tendsto.comp hnn

end PlanarArxiv.Concentration
