import ProfileEndpointsRapidSource
import ProfileEndpointsVolterraTail

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.ProfileEndpoints
open LargeRatioCorrector

theorem actual_endpoint_v_rapid_tail {N:ℝ} (hN:0 < N) :
    ∃C:ℝ,0 < C ∧ ∀r≥1,
      |lowerEndpointSolution.v r+2*Real.log r-Real.log 4| ≤ C*r^(-N) := by
  obtain ⟨K,hK,hsource⟩ := actual_endpoint_source_rapid_decay
    (show 0 ≤ N+4 by linarith)
  refine ⟨K/(N+1),by positivity,?_⟩
  intro r hr
  have hv : ∀r>0,lowerEndpointSolution.v r=lowerEndpointSolution.v 0-
      (∫t in 0..r,t*Real.log (r/t)*Real.exp (lowerEndpointSolution.u t)) := by
    intro r hr
    have hh := lowerEndpointSolution.equation_v.volterra hr
    simpa only [mul_neg,intervalIntegral.integral_neg,sub_eq_add_neg] using hh
  have hh := negative_volterra_power_tail (m:=N+2) (by linarith)
    actual_endpoint_first_mass.1 lower_endpoint_log_moment_integrable
    (fun t _=>(Real.exp_pos _).le) (fun t ht=>by
      simpa only [show -(N+4)=-(N+2)-2 by ring] using hsource t ht) hv hr
  rw [actual_endpoint_first_mass.2,actual_endpoint_log_moment,
    lowerEndpointSolution.initial_v,zero_add] at hh
  have hpow : r^(-(N+2)) ≤ r^(-N) :=
    Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  apply hh.trans
  rw [show N+2-1=N+1 by ring]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- The source error needed by the first component's radial equation is
also genuinely superalgebraic. No asymptotic differential equation is
assumed. -/
theorem actual_endpoint_v_source_rapid_tail {N:ℝ} (hN:0 < N) :
    ∃C:ℝ,0 < C ∧ ∀r≥1,
      |Real.exp (lowerEndpointSolution.v r)-4*r^(-2:ℝ)| ≤ C*r^(-N-2) := by
  obtain ⟨K,hK,ht⟩ := actual_endpoint_v_rapid_tail hN
  refine ⟨Real.exp (Real.log 4+K)*K,by positivity,?_⟩
  intro r hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let L := Real.log 4-2*Real.log r
  have he : |lowerEndpointSolution.v r-L| ≤ K*r^(-N) := by
    convert! ht r hr using 1
    congr 1
    dsimp only [L]
    ring
  have hp : r^(-N) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)
  have hv : lowerEndpointSolution.v r ≤ L+K := by
    nlinarith [le_abs_self (lowerEndpointSolution.v r-L)]
  have hh := exp_difference_le hv (by linarith : L ≤ L+K)
  have hEL : Real.exp L=4*r^(-2:ℝ) := by
    calc
      Real.exp L=Real.exp (Real.log 4)*r^(-2:ℝ) := by
        rw [Real.rpow_def_of_pos hr0,←Real.exp_add]
        congr 1
        dsimp only [L]
        ring
      _=_ := by rw [Real.exp_log (by norm_num : (0:ℝ)<4)]
  have hEK : Real.exp (L+K)=Real.exp (Real.log 4+K)*r^(-2:ℝ) := by
    dsimp only [L]
    rw [Real.rpow_def_of_pos hr0,←Real.exp_add]
    congr 1
    ring
  rw [hEL,hEK] at hh
  apply (hh.trans (mul_le_mul_of_nonneg_left he (by positivity))).trans_eq
  rw [show -N-2=(-2:ℝ)+(-N) by ring,Real.rpow_add hr0]
  ring

end RadialShooting.ProfileEndpoints
