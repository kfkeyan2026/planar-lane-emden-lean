import LargeRatioCorrectorProfileCoefficients

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

theorem prescribed_small_ratio_profile_order {κ r : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hr : 0 ≤ r) :
    let s := massRatioParameter globalSolution κ
    0 ≤ s ∧ (globalSolution s).v r ≤ equalProfile r := by
  have hs : 0 ≤ massRatioParameter globalSolution κ := by
    have hh := (massRatioParameter_strictAnti globalSolution).antitoneOn
      hκ (by norm_num : (1:ℝ) ∈ Ioi 0) hκ1
    simpa only [RadialPower.BoundedGap.actual_shape_at_one] using hh
  refine ⟨hs,?_⟩
  rcases lt_or_eq_of_le hs with hs | hs
  · rcases lt_or_eq_of_le hr with hr | hr
    · have hh := ((solution_ordering equalSolution
        (globalSolution (massRatioParameter globalSolution κ)) hs).1 r hr).2
      change 0 < equalProfile r-(globalSolution (massRatioParameter globalSolution κ)).v r at hh
      linarith
    · subst r
      simp [Solution.initial_v,equalProfile]
  · rw [←hs]
    exact (RadialPower.BoundedGap.actual_symmetric_profile hr).2.le

/-- The reflected side of the shooting interval has genuine uniform
log-radius coefficients; all moments come from the scalar comparison. -/
theorem prescribed_small_ratio_log_coefficients :
    ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ t : ℝ, 0 ≤ t →
      let sol := globalSolution (massRatioParameter globalSolution κ)
      Real.exp (sol.u (Real.exp t)+2*t) ≤ C ∧
      Real.exp (sol.v (Real.exp t)+2*t) ≤
        Real.exp (2*Real.log 8)*Real.exp (-2*t) := by
  let S := shootingEndpoint globalSolution
  let J := ∫r in Ioi (0:ℝ), |r*Real.log r| * Real.exp (equalProfile r)
  refine ⟨Real.exp (S+J),Real.exp_pos _,?_⟩
  intro κ hκ hκ1 t ht sol
  have hm : FiniteMass sol := (massRatioParameter_spec globalSolution hκ).1
  have hs : massRatioParameter globalSolution κ ≤ S := by
    have hh := (massRatioParameter_spec globalSolution hκ).1
    rw [(finite_mass_parameters_interval globalSolution).2] at hh
    exact hh.2.le
  have hi : IntegrableOn (fun r => radialSourceWeight r*‖Real.exp (sol.v r)‖) (Ioi 0) := by
    simpa only [pow_zero,mul_one,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      Solution.complexPotentialDataV] using (sol.complexPotentialDataV hm).base_moment_integrable 0
  have hc : AEStronglyMeasurable (fun r => Real.exp (sol.v r)) (volume.restrict (Ioi 0)) :=
    ((Real.continuous_exp.comp_continuousOn sol.equation_v.continuous).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  obtain ⟨hfi,hji⟩ := radial_source_moments_integrable hc hi
  simp only [smul_eq_mul] at hfi hji
  have hj : (∫r in Ioi (0:ℝ),r*Real.log r*Real.exp (sol.v r)) ≤ J := by
    apply integral_mono_ae hji symmetric_absolute_log_moment_integrable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (prescribed_small_ratio_profile_order hκ hκ1 hr.le).2) (abs_nonneg _))
  have hv : ∀r>0,sol.u r=sol.u 0-(∫y in 0..r,y*Real.log (r/y)*Real.exp (sol.v y)) := by
    intro r hr
    have hh := sol.equation_u.volterra hr
    simpa only [mul_neg,intervalIntegral.integral_neg,sub_eq_add_neg] using hh
  have hh := negative_volterra_logarithmic_upper hfi hji
    (fun r _ => (Real.exp_pos _).le) hv (Real.exp_pos t)
  rw [Real.log_exp,sol.initial_u] at hh
  have hmass := (massRatioParameter_masses globalSolution hκ).1
  change (∫r in Ioi (0:ℝ),r*Real.exp (sol.v r))=2*(1+κ) at hmass
  rw [hmass] at hh
  constructor
  · apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hκ.le ht]
  · have horder := (prescribed_small_ratio_profile_order hκ hκ1 (Real.exp_pos t).le).2
    have he2 : (Real.exp t)^2 = Real.exp (2*t) := by
      rw [show 2*t=t+t by ring,Real.exp_add,pow_two]
    have hlo : Real.log ((Real.exp t)^2/8) ≤ Real.log (1+(Real.exp t)^2/8) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_div (by positivity) (by norm_num),he2,Real.log_exp] at hlo
    dsimp only [equalProfile] at horder
    rw [he2] at horder
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith

end RadialShooting.LargeRatioCorrector
