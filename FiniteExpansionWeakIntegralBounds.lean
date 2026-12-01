import FiniteExpansionWeakIntegral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

namespace RadialPower

variable {α H E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The operator-norm estimate for a weak integral follows from norm
bounds and vector integrability, without an operator measurability premise. -/
theorem norm_weakIntegral_sub_le (μ : Measure α) (L M : H →L[ℝ] E)
    {A B : α → H →L[ℝ] E}
    (hL : ∀ h, L h=∫ a, A a h ∂μ) (hM : ∀ h, M h=∫ a, B a h ∂μ)
    (hA : ∀ h, Integrable (fun a => A a h) μ)
    (hB : ∀ h, Integrable (fun a => B a h) μ)
    {bound : α → ℝ} (hi : Integrable bound μ)
    (hb : ∀ᵐ a ∂μ, ‖A a-B a‖ ≤ bound a) :
    ‖L-M‖ ≤ ∫ a, bound a ∂μ := by
  have hC : 0 ≤ ∫ a, bound a ∂μ := integral_nonneg_of_ae
    (hb.mono (fun a ha => (norm_nonneg (A a-B a)).trans ha))
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro h
  change ‖L h-M h‖ ≤ _
  rw [hL,hM,←integral_sub (hA h) (hB h),←integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.mul_const ‖h‖)
  filter_upwards [hb] with a ha
  exact ((A a-B a).le_opNorm h).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg h))

theorem weakIntegral_continuousAt_of_dominated_difference
    {P : Type*} [NormedAddCommGroup P] (μ : Measure α)
    (L : P → H →L[ℝ] E) (A : P → α → H →L[ℝ] E) {p : P}
    (hL : ∀ q h, L q h=∫ a, A q a h ∂μ)
    (hA : ∀ q h, Integrable (fun a => A q a h) μ)
    {bound : α → ℝ} (hi : Integrable bound μ)
    (hb : ∀ᶠ q in 𝓝 p, ∀ᵐ a ∂μ, ‖A q a-A p a‖ ≤ bound a*‖q-p‖) :
    ContinuousAt L p := by
  have he : ∀ᶠ q in 𝓝 p, ‖L q-L p‖ ≤ (∫ a, bound a ∂μ)*‖q-p‖ := by
    filter_upwards [hb] with q hq
    have hh := norm_weakIntegral_sub_le μ (L q) (L p) (hL q) (hL p)
      (hA q) (hA p) (hi.mul_const ‖q-p‖) hq
    simpa only [integral_mul_const] using hh
  have hlim : Tendsto (fun q => (∫ a, bound a ∂μ)*‖q-p‖) (𝓝 p) (𝓝 0) := by
    have hh : ContinuousAt (fun q => (∫ a, bound a ∂μ)*‖q-p‖) p :=
      continuousAt_const.mul (continuousAt_id.sub continuousAt_const).norm
    simpa only [sub_self,norm_zero,mul_zero] using hh.tendsto
  rw [ContinuousAt,←tendsto_sub_nhds_zero_iff]
  exact squeeze_zero_norm' he hlim

end RadialPower

#print axioms RadialPower.norm_weakIntegral_sub_le
#print axioms RadialPower.weakIntegral_continuousAt_of_dominated_difference
