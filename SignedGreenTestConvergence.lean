import SignedGreenCoreMass
import SignedGreenCoreTest

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology BigOperators

namespace RadialPower.SignedGreen

/-- An actual bounded test with arbitrarily small oscillation on small cores
has vanishing integral. Signed cancellation is assumed only on the single
fixed, disjoint family of radius r0, and is proved for every smaller radius. -/
theorem test_integral_tendsto_zero
    {X I : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [Fintype I]
    (μ : Measure X) (f : ℕ → X → ℝ) (ξ : I → X) (ψ : X → ℝ)
    {C B r₀ : ℝ} (hB : 0 ≤ B)
    (hf : ∀ n, Integrable (f n) μ)
    (hC : ∀ n, (∫ x, |f n x| ∂μ) ≤ C)
    (hψ : AEStronglyMeasurable ψ μ) (hψB : ∀ᵐ x ∂μ, |ψ x| ≤ B)
    (hd : Pairwise (Disjoint on (fun i => Metric.ball (ξ i) r₀)))
    (hmass : ∀ i, Tendsto (fun n => ∫ x in Metric.ball (ξ i) r₀,
      f n x ∂μ) atTop (𝓝 0))
    (htail : ∀ r > 0, Tendsto (fun n =>
      ∫ x in (⋃ i, Metric.ball (ξ i) r)ᶜ, |f n x| ∂μ) atTop (𝓝 0))
    (hosc : ∀ ε > 0, ∃ r > 0, r ≤ r₀ ∧
      ∀ i x, x ∈ Metric.ball (ξ i) r → |ψ x - ψ (ξ i)| ≤ ε) :
    (∀ n, Integrable (fun x => ψ x * f n x) μ) ∧
      Tendsto (fun n => ∫ x, ψ x * f n x ∂μ) atTop (𝓝 0) := by
  classical
  refine ⟨fun n => (hf n).bdd_mul hψ
    (by simpa only [Real.norm_eq_abs] using hψB), ?_⟩
  have hC0 : 0 ≤ C := (integral_nonneg fun x => abs_nonneg (f 0 x)).trans (hC 0)
  apply tendsto_zero_iff_norm_tendsto_zero.2
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall
    (fun n => hb.trans_le (norm_nonneg _)), ?_⟩
  intro ε hε
  let a : ℝ := ε / (2 * (C + 1))
  have ha : 0 < a := div_pos hε (by positivity)
  obtain ⟨r, hr, hrr, hosc⟩ := hosc a ha
  have hs (i : I) : Metric.ball (ξ i) r ⊆ Metric.ball (ξ i) r₀ :=
    Metric.ball_subset_ball hrr
  have hd' : Pairwise (Disjoint on (fun i => Metric.ball (ξ i) r)) := by
    intro i j hij
    exact (hd hij).mono (hs i) (hs j)
  have hm (i : I) : Tendsto (fun n => ∫ x in Metric.ball (ξ i) r,
      f n x ∂μ) atTop (𝓝 0) :=
    smaller_core_mass_tendsto_zero μ f (fun i => Metric.ball (ξ i) r)
      (fun i => Metric.ball (ξ i) r₀) hf (fun _ => measurableSet_ball)
      hs hd hmass (htail r hr) i
  have he : Tendsto (fun n =>
      B * (∫ x in (⋃ i, Metric.ball (ξ i) r)ᶜ, |f n x| ∂μ) +
      ∑ i, |ψ (ξ i)| * |∫ x in Metric.ball (ξ i) r, f n x ∂μ|)
      atTop (𝓝 0) := by
    have hm' (i : I) : Tendsto (fun n => |ψ (ξ i)| *
        |∫ x in Metric.ball (ξ i) r, f n x ∂μ|) atTop (𝓝 0) := by
      simpa using (hm i).abs.const_mul |ψ (ξ i)|
    simpa using ((htail r hr).const_mul B).add (tendsto_finsetSum _ (fun i _ => hm' i))
  have hab : a * C < ε / 2 := by
    have hmul : a * (2 * (C + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  filter_upwards [he.eventually (gt_mem_nhds (half_pos hε))] with n hn
  have hbound := finite_core_test_bound μ (f n) ψ
    (fun i => Metric.ball (ξ i) r) (fun i => ψ (ξ i)) hB ha.le
    (hf n) hψ hψB (fun _ => measurableSet_ball) hd' hosc
  have hmassBound := mul_le_mul_of_nonneg_left (hC n) ha.le
  rw [Real.norm_eq_abs]
  linarith

end RadialPower.SignedGreen
