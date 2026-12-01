import BoundedGapRadialRegularity
import RadialVolterraFarField

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
namespace RadialPower.BoundedGap
open Matching

theorem actual_symmetric_profile {r:ℝ} (hr:0≤r) :
    (globalSolution 0).u r=equalProfile r ∧ (globalSolution 0).v r=equalProfile r :=
  solution_unique (globalSolution 0) equalSolution r hr

theorem actual_symmetric_masses :
    shootingMassA globalSolution 0=4 ∧ shootingMassB globalSolution 0=4 := by
  have hh:=massRatioParameter_masses globalSolution (by norm_num : (0:ℝ)<1)
  rw [actual_shape_at_one] at hh
  norm_num at hh
  exact hh

theorem actual_radial_masses_at_one : radialA 1=4 ∧ radialB 1=4 := by
  simpa only [radialA,radialB,actual_shape_at_one] using actual_symmetric_masses

theorem equal_profile_mass : (∫r in Ioi (0:ℝ),r*Real.exp (equalProfile r))=4 := by
  calc
    _ = shootingMassA globalSolution 0:=by
      unfold shootingMassA
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      exact congrArg (fun y:ℝ=>r*Real.exp y) (actual_symmetric_profile hr.le).2.symm
    _ = 4:=actual_symmetric_masses.1

/-- The explicit symmetric entire profile has its genuine logarithmic tail,
computed before using any matching expansion. -/
theorem equal_profile_log_limit :
    Tendsto (fun r:ℝ=>equalProfile r+4*Real.log r) atTop (𝓝 (2*Real.log 8)) := by
  have hi:Tendsto (fun r:ℝ=>(r⁻¹)^2+1/8) atTop (𝓝 (1/8:ℝ)):=by
    simpa only [zero_pow (by decide : (2:ℕ)≠0),zero_add] using
      (tendsto_inv_atTop_zero.pow 2).add_const (1/8:ℝ)
  have hh:=((hi.log (by norm_num : (1/8:ℝ)≠0)).const_mul (-2))
  have hec:(-2:ℝ)*Real.log (1/8)=2*Real.log 8:=by
    rw [Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (8:ℝ)≠0),Real.log_one]
    ring
  rw [hec] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have he:(r⁻¹)^2+1/8=(1+r^2/8)/r^2:=by field_simp
  rw [he,Real.log_div (by positivity) (pow_ne_zero 2 hr.ne'),Real.log_pow]
  dsimp only [equalProfile]
  ring

/-- The actual logarithmic moment is identified by the proven Volterra
far-field limit and the explicit profile limit. No integral value is assumed. -/
theorem equal_profile_log_moment :
    (∫r in Ioi (0:ℝ),r*Real.log r*Real.exp (equalProfile r))=2*Real.log 8 := by
  let J:=∫r in Ioi (0:ℝ),r*Real.log r*Real.exp (equalProfile r)
  have hc:ContinuousOn (fun r:ℝ=>-Real.exp (equalProfile r)) (Ioi 0):=
    (Real.continuous_exp.comp_continuousOn equalProfile_equation.continuous).neg.mono Ioi_subset_Ici_self
  have hi:IntegrableOn (fun r=>radialSourceWeight r*‖-Real.exp (equalProfile r)‖) (Ioi 0):=by
    simpa only [pow_zero,mul_one,norm_neg,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      Solution.complexPotentialDataV,equalSolution] using
      (equalSolution.complexPotentialDataV equalSolution_finite_mass).base_moment_integrable 0
  have hv:∀r>0,equalProfile r=equalProfile 0+
      ∫t in 0..r,(t*Real.log (r/t)) • (-Real.exp (equalProfile t)):=by
    intro r hr
    simpa only [smul_eq_mul] using equalProfile_equation.volterra hr
  have hf:∀r≥0,r • deriv equalProfile r=∫t in 0..r,t • (-Real.exp (equalProfile t)):=by
    intro r hr
    rw [(equalProfile_derivative r).deriv]
    simpa only [smul_eq_mul,radialMass] using equalProfile_equation.flux hr
  have hmass:(∫r in Ioi (0:ℝ),r • (-Real.exp (equalProfile r)))= -4:=by
    simp only [smul_eq_mul,mul_neg,integral_neg,equal_profile_mass]
  have hJ:(∫r in Ioi (0:ℝ),(r*Real.log r) • (-Real.exp (equalProfile r)))= -J:=by
    simp only [smul_eq_mul,mul_neg,integral_neg,J]
  have hh: Tendsto (fun r=>equalProfile r+4*Real.log r-J) atTop (𝓝 0):=by
    have hh:=(radial_volterra_far_field (hc.aestronglyMeasurable measurableSet_Ioi) hi hv hf).2
    rw [hmass,hJ] at hh
    convert hh using 1
    funext r
    simp only [equalProfile,Real.log_one,zero_pow (by decide : (2:ℕ)≠0),zero_div,
      add_zero,mul_zero,zero_sub,neg_neg,smul_eq_mul]
    ring
  have hj:Tendsto (fun r=>equalProfile r+4*Real.log r) atTop (𝓝 J):=by
    convert hh.add_const J using 1 <;> simp only [sub_add_cancel,zero_add]
  exact tendsto_nhds_unique hj equal_profile_log_limit

/-- Both entries of the original entire tail tuple at the scalar parameter
are the actual convergent radial integrals, with their exact values. -/
theorem actual_symmetric_entire_coefficients :
    entireCoefficientMap globalSolution 0=((4,4),(2*Real.log 8,2*Real.log 8)) := by
  have hu:(∫r in Ioi (0:ℝ),r*Real.log r*Real.exp ((globalSolution 0).u r))=2*Real.log 8:=by
    calc
      _ = ∫r in Ioi (0:ℝ),r*Real.log r*Real.exp (equalProfile r):=by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        exact congrArg (fun y:ℝ=>r*Real.log r*Real.exp y) (actual_symmetric_profile hr.le).1
      _ = _:=equal_profile_log_moment
  have hv:(∫r in Ioi (0:ℝ),r*Real.log r*Real.exp ((globalSolution 0).v r))=2*Real.log 8:=by
    calc
      _ = ∫r in Ioi (0:ℝ),r*Real.log r*Real.exp (equalProfile r):=by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        exact congrArg (fun y:ℝ=>r*Real.log r*Real.exp y) (actual_symmetric_profile hr.le).2
      _ = _:=equal_profile_log_moment
  rw [entireCoefficientMap_eq_integrals,hu,hv,zero_add]
  change ((shootingMassA globalSolution 0,shootingMassB globalSolution 0),_)=_
  rw [actual_symmetric_masses.1,actual_symmetric_masses.2]

end RadialPower.BoundedGap
