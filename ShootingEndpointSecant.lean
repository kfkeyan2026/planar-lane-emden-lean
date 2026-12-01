import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 5000000

noncomputable section

open Set Filter
open scoped Topology

namespace RadialShooting.EndpointParameter

theorem right_endpoint_secant_of_derivative_limit
    {f g : ℝ → ℝ} {L d : ℝ}
    (hd : ∀x : ℝ, 0<x → HasDerivAt f (g x) x)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 L))
    (hg : Tendsto g (𝓝[>] 0) (𝓝 d)) :
    Tendsto (fun x => (f x-L)/x) (𝓝[>] 0) (𝓝 d) := by
  have hnum :
      ∀ᶠ x in 𝓝[>] (0 : ℝ),
        HasDerivAt (fun y => f y - L) (g x) x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hd x hx).sub_const L
  have hden :
      ∀ᶠ x in 𝓝[>] (0 : ℝ),
        HasDerivAt (fun y : ℝ => y) 1 x :=
    Filter.Eventually.of_forall (fun x => hasDerivAt_id x)
  have hnonzero :
      ∀ᶠ x in 𝓝[>] (0 : ℝ), (1 : ℝ) ≠ 0 :=
    Filter.Eventually.of_forall (fun _ => one_ne_zero)
  have hnum_zero :
      Tendsto (fun x => f x - L) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self] using
      hf.sub (tendsto_const_nhds :
        Tendsto (fun _ : ℝ => L) (𝓝[>] 0) (𝓝 L))
  have hden_zero :
      Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousWithinAt.tendsto
  have hratio :
      Tendsto (fun x => g x / (1 : ℝ)) (𝓝[>] 0) (𝓝 d) := by
    simpa only [div_one] using hg
  exact HasDerivAt.lhopital_zero_nhdsGT
    hnum hden hnonzero hnum_zero hden_zero hratio

end RadialShooting.EndpointParameter
