import ReducedSpatialDerivativeJointContinuity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric
open scoped Topology

namespace RadialPower.ReducedC1

/-- The real directional interpolation theorem yields continuity in the
full operator norm in finite-dimensional physical space. -/
theorem spatial_derivative_operator_joint_continuousAt
    {T E Y : Type*} [TopologicalSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : T → E → Y) (DF : T → E → E →L[ℝ] Y)
    {t₀ : T} {x₀ : E} {S : Set T} (hS : S ∈ 𝓝 t₀)
    {r A α : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hα : 0 < α)
    (hF : ContinuousOn (fun z : T × E => F z.1 z.2) (S ×ˢ ball x₀ (2*r)))
    (hd : ∀ t ∈ S, ∀ x ∈ ball x₀ (2*r), HasFDerivAt (F t) (DF t x) x)
    (hH : ∀ t ∈ S, ∀ x ∈ ball x₀ (2*r), ∀ y ∈ ball x₀ (2*r),
      ‖DF t x-DF t y‖ ≤ A*(dist x y)^α) :
    ContinuousAt (fun z : T × E => DF z.1 z.2) (t₀,x₀) := by
  rw [continuousAt_clm_apply]
  intro v
  by_cases hv : v=0
  · simpa only [hv,map_zero] using (continuousAt_const :
      ContinuousAt (fun _ : T × E => (0:Y)) (t₀,x₀))
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hunit : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ hn]
  have hc := spatial_derivative_direction_joint_continuousAt F DF hS hr hA hα hF hd hH
    (‖v‖⁻¹ • v) hunit
  convert hc.const_smul ‖v‖ using 1
  funext z
  simp only [Pi.smul_apply]
  rw [←map_smul,smul_smul,mul_inv_cancel₀ hn,one_smul]

end RadialPower.ReducedC1
