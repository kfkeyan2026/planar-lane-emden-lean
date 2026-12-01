import SignedGreenIntegralFunctional

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.SignedGreen

variable {X K : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Joint continuity on a compact product makes the genuine kernel tests
a compact subset of the continuous-test Banach space. -/
theorem compact_kernel_family (k : K × X → ℝ) (hk : Continuous k) :
    IsCompact (Set.range (ContinuousMap.curry (⟨k,hk⟩ : C(K × X,ℝ)))) :=
  isCompact_range (ContinuousMap.curry (⟨k,hk⟩ : C(K × X,ℝ))).continuous

omit [CompactSpace K] in
theorem kernel_integral_continuous (μ : Measure X) {f : X → ℝ}
    (hf : Integrable f μ) (k : K × X → ℝ) (hk : Continuous k) :
    Continuous (fun x : K => ∫ y,k (x,y)*f y ∂μ) :=
  (signedIntegralFunctional μ f hf).continuous.comp
    (ContinuousMap.curry (⟨k,hk⟩ : C(K × X,ℝ))).continuous

/-- Weak convergence of the genuine source integrals is uniform for the
entire compact family of kernels; no uniform limit is assumed as an input. -/
theorem signed_kernel_integrals_uniform (μ : Measure X)
    (f : ℕ → X → ℝ) (hf : ∀ n,Integrable (f n) μ)
    {C : ℝ} (hC : 0 ≤ C) (hmass : ∀ n,(∫ y,|f n y| ∂μ) ≤ C)
    (hweak : ∀ ψ : C(X,ℝ), Tendsto (fun n => ∫ y,ψ y*f n y ∂μ) atTop (𝓝 0))
    (k : K × X → ℝ) (hk : Continuous k) :
    (∀ n, Continuous (fun x : K => ∫ y,k (x,y)*f n y ∂μ)) ∧
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : K, |∫ y,k (x,y)*f n y ∂μ| < ε := by
  refine ⟨fun n => kernel_integral_continuous μ (hf n) k hk,?_⟩
  intro ε hε
  have hu := signed_integrals_uniform_on_compact_tests μ f hf hC hmass hweak
    (compact_kernel_family k hk) ε hε
  filter_upwards [hu] with n hn
  intro x
  exact hn ((⟨k,hk⟩ : C(K × X,ℝ)).curry x) ⟨x,rfl⟩

end RadialPower.SignedGreen
