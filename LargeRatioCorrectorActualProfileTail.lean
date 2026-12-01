import LargeRatioCorrectorProfileTail
import LargeRatioCorrectorProfileCoefficients

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

theorem prescribed_ratio_u_quartic_decay {κ r : ℝ} (hκ : 1 ≤ κ) (hr : 1 ≤ r) :
    Real.exp ((globalSolution (massRatioParameter globalSolution κ)).u r) ≤ 64/r^4 := by
  have hh := Real.exp_le_exp.mpr (prescribed_ratio_profile_order hκ (by linarith : 0≤r)).2.1
  rw [equalProfile_exp] at hh
  apply hh.trans
  apply div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤64) (by positivity : 0<r^4)
  nlinarith [sq_nonneg (r^2)]

/-- The actual V-tail has a uniform inverse-square remainder and its
literal logarithmic moment is bounded uniformly before κ ≥ 1. -/
theorem prescribed_ratio_v_uniform_log_tail :
    ∃D:ℝ,0<D ∧ ∀κ:ℝ,1 ≤ κ →
      let sol := globalSolution (massRatioParameter globalSolution κ)
      let d := ∫r in Ioi (0:ℝ),r*Real.log r*Real.exp (sol.u r)
      |d| ≤ D ∧ ∀r:ℝ,1 ≤ r →
        |sol.v r+2*(1+1/κ)*Real.log r-d| ≤ 64/r^2 := by
  let J := ∫r in Ioi (0:ℝ),|r*Real.log r| * Real.exp (equalProfile r)
  refine ⟨|J|+1,by positivity,?_⟩
  intro κ hκ sol d
  have hm : FiniteMass sol := (massRatioParameter_spec globalSolution (by linarith : 0<κ)).1
  have hi : IntegrableOn (fun r => radialSourceWeight r*‖Real.exp (sol.u r)‖) (Ioi 0) := by
    simpa only [pow_zero,mul_one,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      Solution.complexPotentialDataU] using (sol.complexPotentialDataU hm).base_moment_integrable 0
  have hc : AEStronglyMeasurable (fun r => Real.exp (sol.u r)) (volume.restrict (Ioi 0)) :=
    ((Real.continuous_exp.comp_continuousOn sol.equation_u.continuous).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  obtain ⟨hfi,hji⟩ := radial_source_moments_integrable hc hi
  simp only [smul_eq_mul] at hfi hji
  have hd : |d| ≤ J := by
    apply (abs_integral_le_integral_abs).trans
    apply integral_mono_ae hji.abs symmetric_absolute_log_moment_integrable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (prescribed_ratio_profile_order hκ hr.le).2.1) (abs_nonneg _)
  refine ⟨hd.trans (by linarith [le_abs_self J]),?_⟩
  intro r hr
  have hv : ∀r>0,sol.v r=sol.v 0-(∫y in 0..r,y*Real.log (r/y)*Real.exp (sol.u y)) := by
    intro r hr
    have hh := sol.equation_v.volterra hr
    simpa only [mul_neg,intervalIntegral.integral_neg,sub_eq_add_neg] using hh
  have hh := negative_volterra_quartic_tail (by norm_num : (0:ℝ)≤64) hfi hji
    (fun t _ => (Real.exp_pos _).le) (fun t ht => prescribed_ratio_u_quartic_decay hκ ht) hv hr
  rw [sol.initial_v,zero_add] at hh
  have hmass := (massRatioParameter_masses globalSolution (by linarith : 0<κ)).2
  change (∫t in Ioi (0:ℝ),t*Real.exp (sol.u t))=2*(1+1/κ) at hmass
  rw [hmass] at hh
  exact hh

end RadialShooting.LargeRatioCorrector
