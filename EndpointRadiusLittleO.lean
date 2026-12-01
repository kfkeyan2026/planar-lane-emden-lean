import EndpointRadiusPhysicalScale

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialShooting.EndpointRadius

theorem ratio_infinite_iff_quadratic_littleO (p κ : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hκ : Tendsto κ atTop atTop) :
    Tendsto (fun n => p n/κ n) atTop atTop ↔
      (fun n => κ n*p n) =o[atTop] (fun n => (p n)^2) := by
  have hzero : ∀n,(p n)^2=0 → κ n*p n=0 := by
    intro n hn
    have he : p n=0 := (sq_eq_zero_iff).mp hn
    rw [he,mul_zero]
  have heq : (fun n => (κ n*p n)/(p n)^2)=(fun n => κ n/p n) := by
    funext n
    by_cases hn : p n=0
    · simp only [hn,mul_zero,zero_pow (by norm_num : (2:ℕ)≠0),div_zero]
    · field_simp
  rw [Asymptotics.isLittleO_iff_tendsto hzero,heq]
  constructor
  · intro ht
    simpa only [Function.comp_def,inv_div] using tendsto_inv_atTop_zero.comp ht
  · intro ht
    have hright : Tendsto (fun n => κ n/p n) atTop (𝓝[>] (0:ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨ht,?_⟩
      filter_upwards [hp.eventually_gt_atTop 0,hκ.eventually_gt_atTop 0] with n hpn hκn
      exact div_pos hκn hpn
    simpa only [Function.comp_def,inv_div] using tendsto_inv_nhdsGT_zero.comp hright

end RadialShooting.EndpointRadius
