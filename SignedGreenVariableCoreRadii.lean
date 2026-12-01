import SignedGreenLInfinityCriterion

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology BigOperators ENNReal

namespace RadialPower.SignedGreen

/-- The fixed disjoint balls may have different radii; finite positivity gives
a common radius, and exterior tightness transfers their signed cancellation. -/
theorem fixed_cores_have_common_cancelling_radius
    {X I : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [Fintype I]
    (μ : Measure X) (f : ℕ → X → ℝ) (ξ : I → X) (r : I → ℝ)
    (hr : ∀ i, 0 < r i) (hf : ∀ n, Integrable (f n) μ)
    (hd : Pairwise (Disjoint on (fun i => Metric.ball (ξ i) (r i))))
    (hm : ∀ i, Tendsto (fun n => ∫ x in Metric.ball (ξ i) (r i),
      f n x ∂μ) atTop (𝓝 0))
    (he : ∀ a > 0, Tendsto (fun n => ∫ x in (⋃ i, Metric.ball (ξ i) a)ᶜ,
      |f n x| ∂μ) atTop (𝓝 0)) :
    ∃ r₀ > 0, (∀ i, r₀ ≤ r i) ∧
      Pairwise (Disjoint on (fun i => Metric.ball (ξ i) r₀)) ∧
      ∀ i, Tendsto (fun n => ∫ x in Metric.ball (ξ i) r₀,
        f n x ∂μ) atTop (𝓝 0) := by
  classical
  let S : Finset ℝ := insert 1 (Finset.univ.image r)
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let r₀ := S.min' hS
  have hr₀ : 0 < r₀ := by
    apply (Finset.lt_min'_iff S hS).2
    intro y hy
    rcases Finset.mem_insert.1 hy with h | h
    · simpa only [h] using (zero_lt_one : (0 : ℝ) < 1)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h
      exact hr i
  have hle (i : I) : r₀ ≤ r i :=
    Finset.min'_le S (r i) (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))
  have hsub (i : I) : Metric.ball (ξ i) r₀ ⊆ Metric.ball (ξ i) (r i) :=
    Metric.ball_subset_ball (hle i)
  refine ⟨r₀, hr₀, hle, ?_, ?_⟩
  · intro i j hij
    exact (hd hij).mono (hsub i) (hsub j)
  · exact smaller_core_mass_tendsto_zero μ f (fun i => Metric.ball (ξ i) r₀)
      (fun i => Metric.ball (ξ i) (r i)) hf (fun _ => measurableSet_ball)
      hsub hd hm (he r₀ hr₀)

/-- Literal original L-infinity sources and fixed disjoint interior core balls
of arbitrary positive radii imply convergence against all continuous tests. -/
theorem continuous_tests_of_fixed_core_balls
    {X I : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [Fintype I]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {Ω : Set X} (hΩ : MeasurableSet Ω) (hcompact : IsCompact (closure Ω))
    (f : ℕ → X → ℝ) (ξ : I → X) (ξn : I → ℕ → X) (δ : I → ℕ → ℝ)
    (r : I → ℝ) (hr : ∀ i, 0 < r i) {C : ℝ}
    (hinside : ∀ i, Metric.ball (ξ i) (r i) ⊆ Ω)
    (hdisjoint : Pairwise (Disjoint on (fun i => Metric.ball (ξ i) (r i))))
    (hf : ∀ n, MemLp (f n) ∞ (μ.restrict Ω))
    (hC : ∀ n, (∫ x in Ω, |f n x| ∂μ) ≤ C)
    (hξ : ∀ i, Tendsto (ξn i) atTop (𝓝 (ξ i)))
    (hδ : ∀ i, Tendsto (δ i) atTop (𝓝 0))
    (htight : Tendsto (fun R : ℝ => Filter.limsup
      (fun n => ∫ x in Ω \ ⋃ i, Metric.ball (ξn i n) (R * δ i n),
        |f n x| ∂μ) atTop) atTop (𝓝 0))
    (hmass : ∀ i, Tendsto (fun n => ∫ x in Metric.ball (ξ i) (r i),
      f n x ∂μ) atTop (𝓝 0)) :
    ∀ ψ : X → ℝ, ContinuousOn ψ (closure Ω) →
      (∀ n, IntegrableOn (fun x => ψ x * f n x) Ω μ) ∧
      Tendsto (fun n => ∫ x in Ω, ψ x * f n x ∂μ) atTop (𝓝 0) := by
  let ν : Measure X := μ.restrict Ω
  have hfin : μ Ω < ∞ := (measure_mono subset_closure).trans_lt hcompact.measure_lt_top
  let : IsFiniteMeasure ν := ⟨by simpa [ν] using hfin⟩
  have hi (n : ℕ) : Integrable (f n) ν := MemLp.integrable le_top (hf n)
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
  have he (a : ℝ) (ha : 0 < a) :=
    fixed_exterior_mass_tendsto_zero ν f ξ ξn δ hi hC hξ hδ htight' ha
  have hm (i : I) : Tendsto (fun n => ∫ x in Metric.ball (ξ i) (r i),
      f n x ∂ν) atTop (𝓝 0) := by
    simpa only [ν, Measure.restrict_restrict_of_subset (hinside i)] using hmass i
  obtain ⟨r₀, hr₀, hle, hd, hm₀⟩ :=
    fixed_cores_have_common_cancelling_radius ν f ξ r hr hi hdisjoint hm he
  have hinside₀ (i : I) : Metric.ball (ξ i) r₀ ⊆ Ω :=
    (Metric.ball_subset_ball (hle i)).trans (hinside i)
  have hm₀' (i : I) : Tendsto (fun n => ∫ x in Metric.ball (ξ i) r₀,
      f n x ∂μ) atTop (𝓝 0) := by
    simpa only [ν, Measure.restrict_restrict_of_subset (hinside₀ i)] using hm₀ i
  exact continuous_tests_of_lInfinity_sources μ hΩ hcompact f ξ ξn δ hr₀ hinside₀
    hd hf hC hξ hδ htight hm₀'

end RadialPower.SignedGreen
