import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section

namespace RadialPower.ReducedEquations

open Set Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem invertible_derivative_local_lower_bound
    {F : E → E} {x₀ : E} (L : E ≃L[ℝ] E)
    (hF : HasFDerivAt F L.toContinuousLinearMap x₀) (hz : F x₀ = 0) :
    ∃ r C c : ℝ, 0 < r ∧ 0 < C ∧ 0 < c ∧
      ∀ x ∈ ball x₀ r, ‖x-x₀‖ ≤ C*‖F x‖ ∧ c*‖x-x₀‖ ≤ ‖F x‖ := by
  have hL : Topology.IsInducing (L.toContinuousLinearMap : E → E) :=
    L.toHomeomorph.isEmbedding.isInducing
  have hbig :
      (fun x : E => x - x₀) =O[𝓝 x₀] (fun x : E => F x - F x₀) :=
    (hF.isTheta_sub hL).isBigO_symm
  obtain ⟨C, hC, hbound⟩ := hbig.exists_pos
  have hset : {x : E | ‖x - x₀‖ ≤ C * ‖F x‖} ∈ 𝓝 x₀ := by
    change ∀ᶠ x in 𝓝 x₀, ‖x - x₀‖ ≤ C * ‖F x‖
    simpa only [hz, sub_zero] using hbound.bound
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hset
  refine ⟨r, C, C⁻¹, hr, hC, inv_pos.mpr hC, ?_⟩
  intro x hx
  have hupper : ‖x - x₀‖ ≤ C * ‖F x‖ := hball hx
  refine ⟨hupper, ?_⟩
  have hlower :=
    mul_le_mul_of_nonneg_left hupper (le_of_lt (inv_pos.mpr hC))
  simpa only [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hC), one_mul] using hlower

theorem invertible_derivative_perturbed_zero_rate
    {F : E → E} {x₀ : E} (L : E ≃L[ℝ] E)
    (hF : HasFDerivAt F L.toContinuousLinearMap x₀) (hz : F x₀ = 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ (G : E → E) (ε : ℝ),
      (∀ x ∈ ball x₀ r, ‖G x-F x‖ ≤ ε) →
      ∀ x ∈ ball x₀ r, G x = 0 → ‖x-x₀‖ ≤ C*ε := by
  obtain ⟨r, C, c, hr, hC, _, hlocal⟩ :=
    invertible_derivative_local_lower_bound L hF hz
  refine ⟨r, C, hr, hC, ?_⟩
  intro G ε hG x hx hzero
  have hFx : ‖F x‖ ≤ ε := by
    simpa only [hzero, zero_sub, norm_neg] using hG x hx
  calc
    ‖x - x₀‖ ≤ C * ‖F x‖ := (hlocal x hx).1
    _ ≤ C * ε := mul_le_mul_of_nonneg_left hFx (le_of_lt hC)

end RadialPower.ReducedEquations
