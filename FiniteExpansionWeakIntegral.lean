import FiniteExpansionDominatedSmooth
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

namespace RadialPower

variable {α H E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The integral of a family of operators is constructed by integrating
its values on vectors. No strong measurability of the operator-valued
family is assumed; this distinction matters for BCF evaluation maps. -/
def weakIntegralCLM (μ : Measure α) (A : α → H →L[ℝ] E)
    (hi : ∀ h, Integrable (fun a => A a h) μ)
    (bound : α → ℝ) (hbi : Integrable bound μ)
    (hb : ∀ᵐ a ∂μ, ‖A a‖ ≤ bound a) : H →L[ℝ] E := by
  let L : H →ₗ[ℝ] E := {
    toFun := fun h => ∫ a, A a h ∂μ
    map_add' := by
      intro h k
      simp only [map_add]
      exact integral_add (hi h) (hi k)
    map_smul' := by
      intro c h
      simp only [map_smul]
      exact integral_smul c (fun a => A a h) }
  apply L.mkContinuous (∫ a, bound a ∂μ)
  intro h
  change ‖∫ a, A a h ∂μ‖ ≤ _
  rw [←integral_mul_const]
  apply norm_integral_le_of_norm_le (hbi.mul_const ‖h‖)
  filter_upwards [hb] with a ha
  exact (A a).le_opNorm h |>.trans (mul_le_mul_of_nonneg_right ha (norm_nonneg h))

omit [CompleteSpace E] in
theorem weakIntegralCLM_apply (μ : Measure α) (A : α → H →L[ℝ] E)
    (hi : ∀ h, Integrable (fun a => A a h) μ)
    (bound : α → ℝ) (hbi : Integrable bound μ)
    (hb : ∀ᵐ a ∂μ, ‖A a‖ ≤ bound a) (h : H) :
    weakIntegralCLM μ A hi bound hbi hb h=∫ a, A a h ∂μ := rfl

omit [CompleteSpace E] in
/-- A dominated quadratic Taylor estimate gives the actual derivative of
the Banach-valued integral, even when its pointwise operator derivatives
are only integrable after applying them to a vector. -/
theorem hasFDerivAt_integral_of_weak_quadratic
    (μ : Measure α) {F : H → α → E} {x : H} {A : α → H →L[ℝ] E}
    (L : H →L[ℝ] E) (hL : ∀ h, L h=∫ a, A a h ∂μ)
    (hi : Integrable (F x) μ) (hA : ∀ h, Integrable (fun a => A a h) μ)
    {bound : α → ℝ} (hbi : Integrable bound μ)
    (hnear : ∀ᶠ h in 𝓝 (0:H), Integrable (F (x+h)) μ ∧
      ∀ᵐ a ∂μ, ‖F (x+h) a-F x a-A a h‖ ≤ bound a*‖h‖^2) :
    HasFDerivAt (fun y => ∫ a, F y a ∂μ) L x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  let C := ∫ a, bound a ∂μ
  have hlim : Tendsto (fun h : H => C*‖h‖) (𝓝 0) (𝓝 0) := by
    have hh : Continuous (fun h : H => C*‖h‖) := continuous_const.mul continuous_norm
    simpa only [norm_zero,mul_zero] using
      hh.tendsto (0:H)
  filter_upwards [hnear,hlim.eventually (Iio_mem_nhds hc)] with h hh hsmall
  have he : (∫ a, F (x+h) a ∂μ)-(∫ a, F x a ∂μ)-L h =
      ∫ a, F (x+h) a-F x a-A a h ∂μ := by
    have hdif : Integrable (fun a => F (x+h) a-F x a) μ := hh.1.sub hi
    rw [integral_sub hdif (hA h),integral_sub hh.1 hi,hL]
  rw [he]
  calc
    _ ≤ ∫ a, bound a*‖h‖^2 ∂μ :=
      norm_integral_le_of_norm_le (hbi.mul_const (‖h‖^2)) hh.2
    _ = C*‖h‖^2 := by rw [integral_mul_const]
    _ = (C*‖h‖)*‖h‖ := by ring
    _ ≤ c*‖h‖ := mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg h)

end RadialPower

#print axioms RadialPower.weakIntegralCLM
#print axioms RadialPower.hasFDerivAt_integral_of_weak_quadratic
