import SignedGreenCompactTests

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.SignedGreen

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

theorem continuous_test_mul_integrable (μ : Measure X) {f : X → ℝ}
    (hf : Integrable f μ) (ψ : C(X,ℝ)) :
    Integrable (fun x => ψ x*f x) μ :=
  hf.bdd_mul ψ.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm ψ x)

theorem continuous_test_integral_bound (μ : Measure X) {f : X → ℝ}
    (hf : Integrable f μ) (ψ : C(X,ℝ)) :
    ‖∫ x,ψ x*f x ∂μ‖ ≤ (∫ x,|f x| ∂μ)*‖ψ‖ := by
  have ha : Integrable (fun x => |f x|) μ := by
    simpa only [Real.norm_eq_abs] using hf.norm
  calc
    ‖∫ x,ψ x*f x ∂μ‖ ≤ ∫ x,‖ψ x*f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x,‖ψ‖*|f x| ∂μ := by
      apply integral_mono ((continuous_test_mul_integrable μ hf ψ).norm) (ha.const_mul _)
      intro x
      change ‖ψ x*f x‖ ≤ ‖ψ‖*|f x|
      rw [norm_mul,Real.norm_eq_abs (f x)]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm ψ x) (abs_nonneg _)
    _ = (∫ x,|f x| ∂μ)*‖ψ‖ := by rw [integral_const_mul,mul_comm]

/-- Genuine integration against an integrable signed density, acting on
the Banach space of continuous tests on the compact underlying space. -/
def signedIntegralLinear (μ : Measure X) (f : X → ℝ) (hf : Integrable f μ) :
    C(X,ℝ) →ₗ[ℝ] ℝ where
  toFun ψ := ∫ x,ψ x*f x ∂μ
  map_add' ψ θ := by
    change (∫ x,(ψ x+θ x)*f x ∂μ) = _
    simp_rw [add_mul]
    exact integral_add (continuous_test_mul_integrable μ hf ψ) (continuous_test_mul_integrable μ hf θ)
  map_smul' a ψ := by
    change (∫ x,(a*ψ x)*f x ∂μ) = a*(∫ x,ψ x*f x ∂μ)
    simp_rw [mul_assoc]
    exact integral_const_mul _ _

def signedIntegralFunctional (μ : Measure X) (f : X → ℝ) (hf : Integrable f μ) :
    C(X,ℝ) →L[ℝ] ℝ :=
  (signedIntegralLinear μ f hf).mkContinuous (∫ x,|f x| ∂μ)
    (continuous_test_integral_bound μ hf)

theorem signedIntegralFunctional_norm_le (μ : Measure X) (f : X → ℝ) (hf : Integrable f μ) :
    ‖signedIntegralFunctional μ f hf‖ ≤ ∫ x,|f x| ∂μ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ => abs_nonneg _)
    (continuous_test_integral_bound μ hf)

/-- The actual signed source integrals converge uniformly on any compact
family of continuous kernels. Both integrability and the norm bound are derived. -/
theorem signed_integrals_uniform_on_compact_tests (μ : Measure X)
    (f : ℕ → X → ℝ) (hf : ∀ n,Integrable (f n) μ)
    {C : ℝ} (hC : 0 ≤ C) (hmass : ∀ n,(∫ x,|f n x| ∂μ) ≤ C)
    (hweak : ∀ ψ : C(X,ℝ), Tendsto (fun n => ∫ x,ψ x*f n x ∂μ) atTop (𝓝 0))
    {S : Set C(X,ℝ)} (hS : IsCompact S) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ ψ ∈ S, |∫ x,ψ x*f n x ∂μ| < ε := by
  exact uniform_on_compact_of_bounded_functionals
    (fun n => signedIntegralFunctional μ (f n) (hf n)) C hC
    (fun n => (signedIntegralFunctional_norm_le μ (f n) (hf n)).trans (hmass n)) hweak hS

end RadialPower.SignedGreen
