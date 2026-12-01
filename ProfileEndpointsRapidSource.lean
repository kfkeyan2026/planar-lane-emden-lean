import ProfileEndpointsMassDistribution
import LargeRatioCorrectorParameterEndpoint
import RadialUniformLogTail

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ENNReal
namespace RadialShooting.ProfileEndpoints
open LargeRatioCorrector

def lowerEndpointSolution : Solution (-shootingEndpoint globalSolution) :=
  globalSolution (-shootingEndpoint globalSolution)

theorem actual_endpoint_values_tendsto {r:ℝ} (hr:0 ≤ r) :
    Tendsto (fun κ:ℝ=>(globalSolution (massRatioParameter globalSolution κ)).u r)
      atTop (𝓝 (lowerEndpointSolution.u r)) ∧
    Tendsto (fun κ:ℝ=>(globalSolution (massRatioParameter globalSolution κ)).v r)
      atTop (𝓝 (lowerEndpointSolution.v r)) := by
  have ht := actual_mass_ratio_parameter_atTop globalSolution
  exact ⟨(solution_family_continuous globalSolution hr).1.continuousAt.tendsto.comp ht,
    (solution_family_continuous globalSolution hr).2.continuousAt.tendsto.comp ht⟩

theorem lower_endpoint_u_scalar_bound {r:ℝ} (hr:0 ≤ r) :
    lowerEndpointSolution.u r ≤ equalProfile r := by
  apply le_of_tendsto (actual_endpoint_values_tendsto hr).1
  filter_upwards [eventually_ge_atTop (1:ℝ)] with κ hκ
  exact (prescribed_ratio_profile_order hκ hr).2.1

/-- Infinite companion mass supplies arbitrary actual radial flux, hence
every polynomial upper bound for the first exponential source. -/
theorem source_rapid_decay_of_infinite_companion {s:ℝ} (sol:Solution s)
    (hInf:extendedRadialMass sol.v=⊤) {m:ℝ} (hm:0 ≤ m) :
    ∃C:ℝ,0 < C ∧ ∀r≥1,Real.exp (sol.u r) ≤ C*r^(-m) := by
  have hc := Real.continuous_exp.comp_continuousOn sol.equation_v.continuous
  have hnot : ¬IntegrableOn (fun r=>r*Real.exp (sol.v r)) (Ioi 0) := by
    intro hi
    exact ((extended_radial_mass_ne_top_iff sol.equation_v.continuous).mpr hi) hInf
  obtain ⟨R,hR,hflux⟩ := radial_mass_unbounded hc (fun r _=>(Real.exp_pos _).le) hnot m
  let T := max R 1
  have hT : 1 ≤ T := le_max_right _ _
  have hmass : m ≤ radialMass (fun r=>Real.exp (sol.v r)) T := by
    apply hflux.le.trans
    apply intervalIntegral.integral_mono_interval le_rfl hR.le (le_max_left R 1)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact mul_nonneg hr.1.le (Real.exp_pos _).le
    · exact ((continuousOn_id.mul hc).mono (fun _ hr=>hr.1)).intervalIntegrable_of_Icc
        (by positivity)
  have hf := sol.negative_equation_u.flux (zero_le_one.trans hT)
  have hF : m ≤ -T*sol.du T := by change T*(-sol.du T)=_ at hf; nlinarith
  refine ⟨Real.exp (s+m*Real.log T),Real.exp_pos _,?_⟩
  intro r hr
  have hlog := sol.equation_u.log_upper_of_negative_flux
    (fun r _=>neg_nonpos.mpr (Real.exp_pos _).le)
    (fun r hr=>(sol.decrease_and_tendsto.2.2.1 r hr).1) hm hT hF hr
  calc
    Real.exp (sol.u r) ≤ Real.exp (s+m*Real.log T-m*Real.log r) := Real.exp_le_exp.mpr hlog
    _=Real.exp (s+m*Real.log T)*r^(-m) := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hr),←Real.exp_add]
      congr 1
      ring

theorem actual_endpoint_source_rapid_decay {m:ℝ} (hm:0 ≤ m) :
    ∃C:ℝ,0 < C ∧ ∀r≥1,Real.exp (lowerEndpointSolution.u r) ≤ C*r^(-m) :=
  source_rapid_decay_of_infinite_companion lowerEndpointSolution
    (shooting_endpoint_masses globalSolution).2.2.1 hm

theorem lower_endpoint_log_moment_integrable :
    IntegrableOn (fun r=>r*Real.log r*Real.exp (lowerEndpointSolution.u r)) (Ioi 0) := by
  apply symmetric_absolute_log_moment_integrable.mono'
    ((Real.continuous_mul_log.continuousOn.mul
      (Real.continuous_exp.comp_continuousOn lowerEndpointSolution.equation_u.continuous)).mono
        Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change ‖r*Real.log r*Real.exp (lowerEndpointSolution.u r)‖ ≤
    |r*Real.log r| * Real.exp (equalProfile r)
  rw [Real.norm_eq_abs,abs_mul (r*Real.log r),abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (lower_endpoint_u_scalar_bound hr.le))
    (abs_nonneg _)

theorem actual_log_moment_tendsto_endpoint :
    Tendsto actualLogMoment atTop
      (𝓝 (∫r in Ioi (0:ℝ),r*Real.log r*Real.exp (lowerEndpointSolution.u r))) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (bound:=fun r=>|r*Real.log r| * Real.exp (equalProfile r))
  · apply Filter.Eventually.of_forall
    intro κ
    exact ((Real.continuous_mul_log.continuousOn.mul
      (Real.continuous_exp.comp_continuousOn (globalSolution
        (massRatioParameter globalSolution κ)).equation_u.continuous)).mono
          Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with κ hκ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change ‖r*Real.log r*Real.exp ((globalSolution (massRatioParameter globalSolution κ)).u r)‖ ≤
      |r*Real.log r| * Real.exp (equalProfile r)
    rw [Real.norm_eq_abs,abs_mul (r*Real.log r),abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (prescribed_ratio_profile_order hκ hr.le).2.1) (abs_nonneg _)
  · exact symmetric_absolute_log_moment_integrable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (Real.continuous_exp.continuousAt.tendsto.comp
      (actual_endpoint_values_tendsto hr.le).1).const_mul (r*Real.log r)

theorem actual_endpoint_log_moment :
    (∫r in Ioi (0:ℝ),r*Real.log r*Real.exp (lowerEndpointSolution.u r))=Real.log 4 := by
  have he := Real.continuous_exp.continuousAt.tendsto.comp actual_log_moment_tendsto_endpoint
  have hh := tendsto_nhds_unique he actual_exp_log_moment_tendsto
  rw [←Real.exp_log (by norm_num : (0:ℝ)<4)] at hh
  exact Real.exp_injective hh

theorem actual_endpoint_first_mass :
    IntegrableOn (fun r=>r*Real.exp (lowerEndpointSolution.u r)) (Ioi 0) ∧
    (∫r in Ioi (0:ℝ),r*Real.exp (lowerEndpointSolution.u r))=2 := by
  have hm : extendedRadialMass lowerEndpointSolution.u=2 :=
    (shooting_endpoint_masses globalSolution).2.2.2
  have hi : IntegrableOn (fun r=>r*Real.exp (lowerEndpointSolution.u r)) (Ioi 0) :=
    (extended_radial_mass_ne_top_iff lowerEndpointSolution.equation_u.continuous).mp
      (by rw [hm]; norm_num)
  refine ⟨hi,?_⟩
  rw [extended_radial_mass_eq_integral hi] at hm
  have hn : 0 ≤ ∫r in Ioi (0:ℝ),r*Real.exp (lowerEndpointSolution.u r) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg hr.le (Real.exp_pos _).le
  have hh := congrArg ENNReal.toReal hm
  simpa only [ENNReal.toReal_ofReal hn,ENNReal.toReal_ofNat] using hh

end RadialShooting.ProfileEndpoints
