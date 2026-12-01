import FiniteExpansionWeakMultilinear
import Mathlib.Analysis.Calculus.ContDiff.Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

variable {α H E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A weak integral of multilinear maps is differentiable in operator norm
when its actual pointwise Taylor remainder has an integrable quadratic bound.
No strong measurability of the operator-valued integrand is required. -/
theorem hasFDerivAt_weakMultilinear_of_quadratic
    (μ : Measure α) (n : ℕ) (L : H → H [×n]→L[ℝ] E)
    (A : H → α → H [×n]→L[ℝ] E) {x : H}
    (D : H →L[ℝ] H [×n]→L[ℝ] E) (B : α → H →L[ℝ] H [×n]→L[ℝ] E)
    (hL : ∀ᶠ y in 𝓝 x, ∀ v, L y v = ∫ a, A y a v ∂μ)
    (hA : ∀ᶠ y in 𝓝 x, ∀ v, Integrable (fun a => A y a v) μ)
    (hD : ∀ h v, D h v = ∫ a, B a h v ∂μ)
    (hB : ∀ h v, Integrable (fun a => B a h v) μ)
    {bound : α → ℝ} (hi : Integrable bound μ)
    (hb : ∀ᶠ h in 𝓝 (0:H), ∀ᵐ a ∂μ,
      ‖A (x+h) a - A x a - B a h‖ ≤ bound a * ‖h‖^2) :
    HasFDerivAt L D x := by
  have hxL := hL.self_of_nhds
  have hxA := hA.self_of_nhds
  have hadd : Tendsto (fun h : H => x+h) (𝓝 0) (𝓝 x) := by
    have hh : Continuous (fun h : H => x+h) := continuous_const.add continuous_id
    simpa only [add_zero] using hh.tendsto (0:H)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  let C := ∫ a, bound a ∂μ
  have hlim : Tendsto (fun h : H => C*‖h‖) (𝓝 0) (𝓝 0) := by
    have hh : Continuous (fun h : H => C*‖h‖) := continuous_const.mul continuous_norm
    simpa only [norm_zero,mul_zero] using hh.tendsto (0:H)
  filter_upwards [hadd.eventually hL,hadd.eventually hA,hb,
    hlim.eventually (Iio_mem_nhds hc)] with h hyL hyA hh hsmall
  have hm : ∀ v, (L x+D h) v=∫ a, (A x a+B a h) v ∂μ := by
    intro v
    simp only [add_apply]
    rw [hxL,hD,integral_add (hxA v) (hB h v)]
  have hib : ∀ v, Integrable (fun a => (A x a+B a h) v) μ := by
    intro v
    exact (hxA v).add (hB h v)
  have hbound : ∀ᵐ a ∂μ, ‖A (x+h) a-(A x a+B a h)‖ ≤ bound a*‖h‖^2 := by
    simpa only [sub_add_eq_sub_sub] using hh
  have hnorm := norm_weakMultilinear_sub_le μ n (L (x+h)) (L x+D h)
    hyL hm hyA hib (hi.mul_const (‖h‖^2)) hbound
  rw [integral_mul_const] at hnorm
  calc
    ‖L (x+h)-L x-D h‖ = ‖L (x+h)-(L x+D h)‖ := by rw [sub_add_eq_sub_sub]
    _ ≤ C*‖h‖^2 := hnorm
    _ = (C*‖h‖)*‖h‖ := by ring
    _ ≤ c*‖h‖ := mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg h)

theorem weakMultilinear_continuousAt_of_dominated_difference
    (μ : Measure α) (n : ℕ) (L : H → H [×n]→L[ℝ] E)
    (A : H → α → H [×n]→L[ℝ] E) {x : H}
    (hL : ∀ᶠ y in 𝓝 x, ∀ v, L y v=∫ a, A y a v ∂μ)
    (hA : ∀ᶠ y in 𝓝 x, ∀ v, Integrable (fun a => A y a v) μ)
    {bound : α → ℝ} (hi : Integrable bound μ)
    (hb : ∀ᶠ y in 𝓝 x, ∀ᵐ a ∂μ, ‖A y a-A x a‖ ≤ bound a*‖y-x‖) :
    ContinuousAt L x := by
  have hxL := hL.self_of_nhds
  have hxA := hA.self_of_nhds
  have he : ∀ᶠ y in 𝓝 x, ‖L y-L x‖ ≤ (∫ a, bound a ∂μ)*‖y-x‖ := by
    filter_upwards [hL,hA,hb] with y hyL hyA hyb
    simpa only [integral_mul_const] using
      norm_weakMultilinear_sub_le μ n (L y) (L x) hyL hxL hyA hxA
        (hi.mul_const ‖y-x‖) hyb
  have hlim : Tendsto (fun y => (∫ a, bound a ∂μ)*‖y-x‖) (𝓝 x) (𝓝 0) := by
    have hh : ContinuousAt (fun y => (∫ a, bound a ∂μ)*‖y-x‖) x :=
      continuousAt_const.mul (continuousAt_id.sub continuousAt_const).norm
    simpa only [sub_self,norm_zero,mul_zero] using hh.tendsto
  rw [ContinuousAt,←tendsto_sub_nhds_zero_iff]
  exact squeeze_zero_norm' he hlim

end RadialPower

#print axioms RadialPower.hasFDerivAt_weakMultilinear_of_quadratic
#print axioms RadialPower.weakMultilinear_continuousAt_of_dominated_difference
