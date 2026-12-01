import ReversePohozaevKernelLower

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PlanarPDE.KnownEntire
open RadialPower.ReversePohozaev

/-- The genuine locally singular Newton term vanishes at infinity when
the density itself vanishes. Translation preserves the actual kernel mass. -/
theorem negative_log_convolution_tendsto_zero {f : ℂ → ℝ}
    (hf : Continuous f) (hn : ∀y,0≤f y) {M : ℝ} (hM : 0≤M)
    (hb : ∀y,f y≤M) (ht : Tendsto f (cocompact ℂ) (𝓝 0)) :
    Tendsto (fun x : ℂ => ∫y,f y*negativeLogKernel (x-y))
      (cocompact ℂ) (𝓝 0) := by
  apply NormedAddGroup.tendsto_nhds_zero.mpr
  intro ε hε
  let K := ∫z : ℂ,negativeLogKernel z
  have hK : 0≤K := integral_nonneg negativeLogKernel_nonneg
  let η := ε/(K+1)
  have hη : 0<η := by dsimp [η];positivity
  have hsmall := (NormedAddGroup.tendsto_nhds_zero.mp ht) η hη
  rw [←Metric.cobounded_eq_cocompact] at hsmall
  obtain ⟨R,-,hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hsmall
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (R+2)] with x hx
  have hbound (y : ℂ) : f y*negativeLogKernel (x-y)≤η*negativeLogKernel (x-y) := by
    by_cases hy : x-y∈ball (0:ℂ) 1
    · have hd : ‖x-y‖<1 := by simpa only [mem_ball,dist_zero_right] using hy
      have hyR : R≤‖y‖ := by
        have hh := norm_sub_le y (y-x)
        rw [sub_sub_cancel,norm_sub_rev y x] at hh
        nlinarith
      have hh := hR hyR
      rw [Real.norm_eq_abs,abs_of_nonneg (hn y)] at hh
      exact mul_le_mul_of_nonneg_right hh.le (negativeLogKernel_nonneg _)
    · simp only [negativeLogKernel,indicator_of_notMem hy,mul_zero,le_refl]
  have hi := integrable_mul_negativeLogKernel hf hM hn hb x
  have hiη := (integrable_negativeLogKernel_sub_left x).const_mul η
  have hle := integral_mono hi hiη hbound
  rw [integral_const_mul,integral_negativeLogKernel_sub_left] at hle
  have hnonneg : 0≤∫y,f y*negativeLogKernel (x-y) :=
    integral_nonneg (fun y=>mul_nonneg (hn y) (negativeLogKernel_nonneg _))
  rw [Real.norm_eq_abs,abs_of_nonneg hnonneg]
  apply hle.trans_lt
  change η*K<ε
  dsimp only [η]
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ (by positivity : 0<K+1)).mpr
  nlinarith

end PlanarPDE.KnownEntire
