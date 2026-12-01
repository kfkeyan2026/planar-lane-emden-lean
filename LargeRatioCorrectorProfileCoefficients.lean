import LargeRatioCorrectorProfileOrder
import LargeRatioCorrectorLogUpper

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

theorem symmetric_absolute_log_moment_integrable :
    IntegrableOn (fun r => |r*Real.log r| * Real.exp (equalProfile r)) (Ioi 0) := by
  have hi : IntegrableOn (fun r => radialSourceWeight r*Real.exp (equalProfile r)) (Ioi 0) := by
    simpa only [pow_zero,mul_one,Solution.complexPotentialDataV,equalSolution] using
      (equalSolution.complexPotentialDataV equalSolution_finite_mass).base_moment_integrable 0
  apply hi.mono' ((Real.continuous_mul_log.abs.continuousOn.mul
    (Real.continuous_exp.comp_continuousOn equalProfile_equation.continuous)).mono
      Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change ‖|r*Real.log r| * Real.exp (equalProfile r)‖ ≤ radialSourceWeight r*Real.exp (equalProfile r)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  dsimp only [radialSourceWeight]
  exact le_add_of_nonneg_left hr.le

/-- The true logarithmic moment of exp U is bounded by the fixed scalar
profile. The possible negative logarithm near zero is retained with abs. -/
theorem prescribed_ratio_u_log_moment_bound {κ : ℝ} (hκ : 1 ≤ κ) :
    let sol := globalSolution (massRatioParameter globalSolution κ)
    (∫r in Ioi (0:ℝ),r*Real.log r*Real.exp (sol.u r)) ≤
      ∫r in Ioi (0:ℝ),|r*Real.log r| * Real.exp (equalProfile r) := by
  let sol := globalSolution (massRatioParameter globalSolution κ)
  have hm : FiniteMass sol := (massRatioParameter_spec globalSolution (by linarith : 0<κ)).1
  have hi : IntegrableOn (fun r => radialSourceWeight r*‖Real.exp (sol.u r)‖) (Ioi 0) := by
    simpa only [pow_zero,mul_one,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      Solution.complexPotentialDataU] using (sol.complexPotentialDataU hm).base_moment_integrable 0
  have hc : AEStronglyMeasurable (fun r => Real.exp (sol.u r)) (volume.restrict (Ioi 0)) :=
    ((Real.continuous_exp.comp_continuousOn sol.equation_u.continuous).mono
    Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hj := (radial_source_moments_integrable hc hi).2
  simp only [smul_eq_mul] at hj
  apply integral_mono_ae hj symmetric_absolute_log_moment_integrable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have ho := (prescribed_ratio_profile_order hκ hr.le).2.1
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ho) (abs_nonneg _))

/-- A fixed coefficient bound in logarithmic radius, obtained from the
actual total mass and the genuine Volterra identity. -/
theorem prescribed_ratio_log_v_coefficient :
    ∃C:ℝ,0<C ∧ ∀κ:ℝ,1 ≤ κ → ∀t:ℝ,0 ≤ t →
      Real.exp ((globalSolution (massRatioParameter globalSolution κ)).v (Real.exp t)+2*t) ≤ C := by
  let J := ∫r in Ioi (0:ℝ),|r*Real.log r| * Real.exp (equalProfile r)
  refine ⟨Real.exp J,Real.exp_pos _,?_⟩
  intro κ hκ t ht
  let sol := globalSolution (massRatioParameter globalSolution κ)
  have hm : FiniteMass sol := (massRatioParameter_spec globalSolution (by linarith : 0<κ)).1
  have hi : IntegrableOn (fun r => radialSourceWeight r*‖Real.exp (sol.u r)‖) (Ioi 0) := by
    simpa only [pow_zero,mul_one,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      Solution.complexPotentialDataU] using (sol.complexPotentialDataU hm).base_moment_integrable 0
  have hc : AEStronglyMeasurable (fun r => Real.exp (sol.u r)) (volume.restrict (Ioi 0)) :=
    ((Real.continuous_exp.comp_continuousOn sol.equation_u.continuous).mono
    Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  obtain ⟨hfi,hji⟩ := radial_source_moments_integrable hc hi
  simp only [smul_eq_mul] at hfi hji
  have hv : ∀r>0,sol.v r=sol.v 0-(∫y in 0..r,y*Real.log (r/y)*Real.exp (sol.u y)) := by
    intro r hr
    have hh := sol.equation_v.volterra hr
    simpa only [mul_neg,intervalIntegral.integral_neg,sub_eq_add_neg] using hh
  have hh := negative_volterra_logarithmic_upper hfi hji
    (fun r _ => (Real.exp_pos _).le) hv (Real.exp_pos t)
  rw [Real.log_exp,sol.initial_v,zero_add] at hh
  have hmass := (massRatioParameter_masses globalSolution (by linarith : 0<κ)).2
  change (∫r in Ioi (0:ℝ),r*Real.exp (sol.u r))=2*(1+1/κ) at hmass
  rw [hmass] at hh
  have hj := prescribed_ratio_u_log_moment_bound hκ
  change (∫r in Ioi (0:ℝ),r*Real.log r*Real.exp (sol.u r)) ≤ J at hj
  apply Real.exp_le_exp.mpr
  change sol.v (Real.exp t)+2*t ≤ J
  have hk : 0 ≤ 1/κ := by positivity
  nlinarith [mul_nonneg hk ht]

end RadialShooting.LargeRatioCorrector
