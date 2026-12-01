import SignedGreenCompactKernelFamily

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace RadialPower.SignedGreen
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {X K : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace K] [CompactSpace K] [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace K] in
theorem operator_kernel_integrable (μ : Measure X) {f : X → ℝ}
    (hf : Integrable f μ) (D : K × X → Plane →L[ℝ] ℝ)
    (hD : Continuous D) (x : K) :
    Integrable (fun y => f y • D (x,y)) μ := by
  let ψ : C(X,Plane →L[ℝ] ℝ) := ⟨fun y => D (x,y),hD.comp (continuous_const.prodMk continuous_id)⟩
  exact hf.smul_bdd ‖ψ‖ ψ.continuous.aestronglyMeasurable
    (Eventually.of_forall fun y => ContinuousMap.norm_coe_le_norm ψ y)

/-- Compactness of the unit ball controls all derivative directions with one
eventual index, giving true operator-norm convergence of the integral. -/
theorem signed_operator_kernel_integrals_uniform (μ : Measure X)
    (f : ℕ → X → ℝ) (hf : ∀ n, Integrable (f n) μ)
    {C : ℝ} (hC : 0 ≤ C) (hmass : ∀ n, (∫ y, |f n y| ∂μ) ≤ C)
    (hweak : ∀ ψ : C(X,ℝ), Tendsto (fun n => ∫ y, ψ y*f n y ∂μ) atTop (𝓝 0))
    (D : K × X → Plane →L[ℝ] ℝ) (hD : Continuous D) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : K,
      ‖∫ y, f n y • D (x,y) ∂μ‖ < ε := by
  let B := closedBall (0 : Plane) 1
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let k : (K × B) × X → ℝ := fun z => D (z.1.1,z.2) z.1.2
  have hk : Continuous k :=
    (hD.comp (continuous_fst.fst.prodMk continuous_snd)).clm_apply
      (continuous_subtype_val.comp continuous_fst.snd)
  intro ε hε
  have hu := (signed_kernel_integrals_uniform μ f hf hC hmass hweak k hk).2
    (ε/2) (by positivity)
  filter_upwards [hu] with n hn
  intro x
  have hb : ‖∫ y, f n y • D (x,y) ∂μ‖ ≤ ε/2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    have hvB : v ∈ B := by simpa only [B,mem_closedBall,dist_zero_right,hv] using (le_refl (1 : ℝ))
    have hh := hn (x,⟨v,hvB⟩)
    have he : (∫ y, f n y • D (x,y) ∂μ) v = ∫ y, D (x,y) v*f n y ∂μ := by
      rw [ContinuousLinearMap.integral_apply (operator_kernel_integrable μ (hf n) D hD x)]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by simp only [_root_.smul_apply,smul_eq_mul,mul_comm]
    rw [he,Real.norm_eq_abs]
    exact hh.le
  linarith

end RadialPower.SignedGreen
