import ProfileEndpointsLocalC2
import ProfileEndpointsEndpointU

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.ProfileEndpoints
open LargeRatioCorrector
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem bounded_parameter_planar_C2_bound {s t B R:ℝ}
    (a:Solution s) (b:Solution t) (hs:s≤B) (ht:t≤B) (hR:0≤R) :
    ∀x:E,‖x‖≤R → profilePairC2Distance a b x≤
      ((1+Real.exp B)*Real.exp ((1+Real.exp B)*R^2)*(R+6))*|s-t| := by
  let H := Real.exp ((1+Real.exp B)*R^2)*|s-t|
  let K := (1+Real.exp B)*H
  have hH : 0≤H := by dsimp only [H]; positivity
  have hK : 0≤K := by dsimp only [K]; positivity
  have hHK : H≤K := by dsimp only [K]; nlinarith [Real.exp_pos B]
  have hv (r:ℝ) (hr:r∈Icc 0 R) : |a.u r-b.u r|+|a.v r-b.v r|≤H := by
    apply (solution_lipschitz b a ht hs hr.1).trans
    have he : Real.exp ((1+Real.exp B)*r^2)≤Real.exp ((1+Real.exp B)*R^2) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by nlinarith [hr.1,hr.2]) (by positivity)
    simpa only [H,mul_comm] using mul_le_mul_of_nonneg_right he (abs_nonneg (s-t))
  have hsrc (r:ℝ) (hr:r∈Icc 0 R) :
      |-Real.exp (a.v r)-(-Real.exp (b.v r))|≤K ∧
      |-Real.exp (a.u r)-(-Real.exp (b.u r))|≤K := by
    have hh := hv r hr
    have hu := exp_difference_le
      ((a.decrease_and_tendsto.2.2.1 r hr.1).1.trans hs)
      ((b.decrease_and_tendsto.2.2.1 r hr.1).1.trans ht)
    have hw := exp_difference_le
      (a.decrease_and_tendsto.2.2.1 r hr.1).2
      (b.decrease_and_tendsto.2.2.1 r hr.1).2
    simp only [Real.exp_zero,one_mul] at hw
    simp only [neg_sub_neg,abs_sub_comm (Real.exp (b.v r)),abs_sub_comm (Real.exp (b.u r))]
    constructor
    · exact hw.trans (by linarith [abs_nonneg (a.u r-b.u r)])
    · apply hu.trans
      dsimp only [K]
      nlinarith [abs_nonneg (a.v r-b.v r),Real.exp_pos B]
  intro x hx
  have hval := (hv ‖x‖ ⟨norm_nonneg x,hx⟩).trans hHK
  have hdu := a.equation_u.planar_gradient_difference_bound b.equation_u
    a.initial_du b.initial_du hR (fun r hr=>(hsrc r hr).1) hx
  have hdv := a.equation_v.planar_gradient_difference_bound b.equation_v
    a.initial_dv b.initial_dv hR (fun r hr=>(hsrc r hr).2) hx
  have hhu := a.equation_u.planar_hessian_difference_bound b.equation_u
    a.initial_du b.initial_du a.planar_source_remainders.1 b.planar_source_remainders.1
      hK hR (fun r hr=>(hsrc r hr).1) hx
  have hhv := a.equation_v.planar_hessian_difference_bound b.equation_v
    a.initial_dv b.initial_dv a.planar_source_remainders.2 b.planar_source_remainders.2
      hK hR (fun r hr=>(hsrc r hr).2) hx
  have hb := mul_le_mul_of_nonneg_left hx hK
  dsimp only [profilePairC2Distance,K,H] at *
  nlinarith

theorem actual_upper_endpoint_planar_C2_convergence {R ε:ℝ} (hR:0≤R) (hε:0<ε) :
    ∀ᶠκ:ℝ in 𝓝[>] 0,∀x:E,‖x‖≤R →
      profilePairC2Distance (globalSolution (massRatioParameter globalSolution κ))
        upperEndpointSolution x<ε := by
  let B := shootingEndpoint globalSolution
  let C := (1+Real.exp B)*Real.exp ((1+Real.exp B)*R^2)*(R+6)
  have hC : 0<C := by dsimp only [C]; positivity
  have ht := actual_mass_ratio_parameter_atZero globalSolution
  have hsmall := (Metric.tendsto_nhds.mp ht) (ε/C) (div_pos hε hC)
  filter_upwards [self_mem_nhdsWithin,hsmall] with κ hκ hnear
  intro x hx
  have hs : massRatioParameter globalSolution κ≤B := by
    have hj := (massRatioParameter_spec globalSolution hκ).1
    rw [(finite_mass_parameters_interval globalSolution).2] at hj
    exact hj.2.le
  have hh := bounded_parameter_planar_C2_bound
    (globalSolution (massRatioParameter globalSolution κ)) upperEndpointSolution hs le_rfl hR x hx
  rw [Real.dist_eq] at hnear
  apply hh.trans_lt
  simpa only [C,mul_comm] using (lt_div_iff₀ hC).mp hnear

end RadialShooting.ProfileEndpoints
