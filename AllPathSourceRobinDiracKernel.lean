import SignedGreenOperatorKernel

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PlanarPDE.AllPathSourceRobin
open RadialPower.SignedGreen
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {X K : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace K] [CompactSpace K] [MeasurableSpace X] [BorelSpace X]

/-- Actual weak Dirac convergence of source integrals is uniform over a
compact family of genuine continuous kernels. -/
theorem dirac_kernel_integrals_uniform (μ : Measure X)
    (f : ℕ→X→ℝ) (hf : ∀n,Integrable (f n) μ) (a : X)
    {C : ℝ} (hC : 0≤C) (hmass : ∀n,(∫y,|f n y|∂μ)≤C)
    (hweak : ∀ψ : C(X,ℝ),Tendsto (fun n=>∫y,ψ y*f n y∂μ) atTop (𝓝 (ψ a)))
    (k : K × X→ℝ) (hk : Continuous k) :
    ∀ε>0,∀ᶠn in atTop,∀x : K,|(∫y,k (x,y)*f n y∂μ)-k (x,a)|<ε := by
  let ev : C(X,ℝ)→L[ℝ]ℝ := ContinuousMap.evalCLM ℝ a
  let L : ℕ→C(X,ℝ)→L[ℝ]ℝ := fun n=>signedIntegralFunctional μ (f n) (hf n)-ev
  have hL (n : ℕ) : ‖L n‖≤C+1 := by
    apply (L n).opNorm_le_bound (by linarith)
    intro ψ
    change ‖(∫y,ψ y*f n y∂μ)-ψ a‖≤(C+1)*‖ψ‖
    calc
      _ ≤ ‖∫y,ψ y*f n y∂μ‖+‖ψ a‖ := norm_sub_le _ _
      _ ≤ (∫y,|f n y|∂μ)*‖ψ‖+‖ψ‖ := add_le_add
        (continuous_test_integral_bound μ (hf n) ψ) (ContinuousMap.norm_coe_le_norm ψ a)
      _ ≤ C*‖ψ‖+‖ψ‖ := add_le_add (mul_le_mul_of_nonneg_right (hmass n) (norm_nonneg _)) le_rfl
      _ = (C+1)*‖ψ‖ := by ring
  have hLt (ψ : C(X,ℝ)) : Tendsto (fun n=>L n ψ) atTop (𝓝 0) := by
    change Tendsto (fun n=>(∫y,ψ y*f n y∂μ)-ψ a) atTop (𝓝 0)
    simpa only [sub_self] using (hweak ψ).sub_const (ψ a)
  intro ε hε
  have hu := uniform_on_compact_of_bounded_functionals L (C+1) (by linarith) hL hLt
    (compact_kernel_family k hk) ε hε
  filter_upwards [hu] with n hn
  intro x
  exact hn ((⟨k,hk⟩ : C(K × X,ℝ)).curry x) ⟨x,rfl⟩

/-- The same actual Dirac limit holds in the operator norm for compact
families of genuine spatial derivatives. -/
theorem dirac_operator_kernel_integrals_uniform (μ : Measure X)
    (f : ℕ→X→ℝ) (hf : ∀n,Integrable (f n) μ) (a : X)
    {C : ℝ} (hC : 0≤C) (hmass : ∀n,(∫y,|f n y|∂μ)≤C)
    (hweak : ∀ψ : C(X,ℝ),Tendsto (fun n=>∫y,ψ y*f n y∂μ) atTop (𝓝 (ψ a)))
    (D : K × X→Plane→L[ℝ]ℝ) (hD : Continuous D) :
    ∀ε>0,∀ᶠn in atTop,∀x : K,‖(∫y,f n y • D (x,y)∂μ)-D (x,a)‖<ε := by
  let B := closedBall (0:Plane) 1
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let k : (K × B) × X→ℝ := fun z=>D (z.1.1,z.2) z.1.2
  have hk : Continuous k := (hD.comp (continuous_fst.fst.prodMk continuous_snd)).clm_apply
    (continuous_subtype_val.comp continuous_fst.snd)
  intro ε hε
  have hu := dirac_kernel_integrals_uniform μ f hf a hC hmass hweak k hk (ε/2) (half_pos hε)
  filter_upwards [hu] with n hn
  intro x
  have hb : ‖(∫y,f n y • D (x,y)∂μ)-D (x,a)‖≤ε/2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    have hvB : v∈B := by simpa only [B,mem_closedBall,dist_zero_right,hv] using (le_refl (1:ℝ))
    have hh := hn (x,⟨v,hvB⟩)
    have he : (∫y,f n y • D (x,y)∂μ) v = ∫y,D (x,y) v*f n y∂μ := by
      rw [ContinuousLinearMap.integral_apply (operator_kernel_integrable μ (hf n) D hD x)]
      apply integral_congr_ae
      exact Eventually.of_forall fun y=>by simp only [_root_.smul_apply,smul_eq_mul,mul_comm]
    rw [_root_.sub_apply,he,Real.norm_eq_abs]
    exact hh.le
  linarith

end PlanarPDE.AllPathSourceRobin
