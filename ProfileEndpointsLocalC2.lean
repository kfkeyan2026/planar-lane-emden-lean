import ProfileEndpointsRapidSource
import RadialPlanarJetBounds
import RadialShootingPlanar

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

/-- Literal planar value, Frechet gradient, and Frechet Hessian distance,
including the radial center. -/
def profilePairC2Distance {s t:ℝ} (a:Solution s) (b:Solution t) (x:E) : ℝ :=
  |a.u ‖x‖-b.u ‖x‖|+|a.v ‖x‖-b.v ‖x‖|+
  ‖fderiv ℝ (fun y:E=>a.u ‖y‖) x-fderiv ℝ (fun y:E=>b.u ‖y‖) x‖+
  ‖fderiv ℝ (fun y:E=>a.v ‖y‖) x-fderiv ℝ (fun y:E=>b.v ‖y‖) x‖+
  ‖fderiv ℝ (fderiv ℝ (fun y:E=>a.u ‖y‖)) x-
    fderiv ℝ (fderiv ℝ (fun y:E=>b.u ‖y‖)) x‖+
  ‖fderiv ℝ (fderiv ℝ (fun y:E=>a.v ‖y‖)) x-
    fderiv ℝ (fderiv ℝ (fun y:E=>b.v ‖y‖)) x‖

theorem nonpositive_parameter_planar_C2_bound {s t R:ℝ}
    (a:Solution s) (b:Solution t) (hs:s ≤ 0) (ht:t ≤ 0) (hR:0 ≤ R) :
    ∀x:E,‖x‖ ≤ R → profilePairC2Distance a b x ≤
      (Real.exp (2*R^2)*(R+6))*|s-t| := by
  let H := Real.exp (2*R^2)*|s-t|
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hv (r:ℝ) (hr:r∈Icc 0 R) : |a.u r-b.u r|+|a.v r-b.v r| ≤ H := by
    have hh := solution_lipschitz b a ht hs hr.1
    simp only [Real.exp_zero] at hh
    apply hh.trans
    have he : Real.exp ((1+1)*r^2) ≤ Real.exp (2*R^2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hr.1,hr.2]
    simpa only [H,mul_comm] using mul_le_mul_of_nonneg_right he (abs_nonneg (s-t))
  have hsrc (r:ℝ) (hr:r∈Icc 0 R) :
      |-Real.exp (a.v r)-(-Real.exp (b.v r))| ≤ H ∧
      |-Real.exp (a.u r)-(-Real.exp (b.u r))| ≤ H := by
    have hh := hv r hr
    have hu := exp_difference_le
      ((a.decrease_and_tendsto.2.2.1 r hr.1).1.trans hs)
      ((b.decrease_and_tendsto.2.2.1 r hr.1).1.trans ht)
    have hw := exp_difference_le
      (a.decrease_and_tendsto.2.2.1 r hr.1).2
      (b.decrease_and_tendsto.2.2.1 r hr.1).2
    simp only [Real.exp_zero,one_mul] at hu hw
    simp only [neg_sub_neg,abs_sub_comm (Real.exp (b.v r)),abs_sub_comm (Real.exp (b.u r))]
    constructor <;> linarith [abs_nonneg (a.u r-b.u r),abs_nonneg (a.v r-b.v r)]
  intro x hx
  have hval := hv ‖x‖ ⟨norm_nonneg x,hx⟩
  have hdu := a.equation_u.planar_gradient_difference_bound b.equation_u
    a.initial_du b.initial_du hR (fun r hr=>(hsrc r hr).1) hx
  have hdv := a.equation_v.planar_gradient_difference_bound b.equation_v
    a.initial_dv b.initial_dv hR (fun r hr=>(hsrc r hr).2) hx
  have hhu := a.equation_u.planar_hessian_difference_bound b.equation_u
    a.initial_du b.initial_du a.planar_source_remainders.1 b.planar_source_remainders.1
      hH hR (fun r hr=>(hsrc r hr).1) hx
  have hhv := a.equation_v.planar_hessian_difference_bound b.equation_v
    a.initial_dv b.initial_dv a.planar_source_remainders.2 b.planar_source_remainders.2
      hH hR (fun r hr=>(hsrc r hr).2) hx
  have hb := mul_le_mul_of_nonneg_left hx hH
  dsimp only [profilePairC2Distance,H] at *
  nlinarith

/-- Actual convergence on every planar closed ball, including both
ordinary derivatives at its center; no spatial jet convergence premise. -/
theorem actual_endpoint_planar_C2_convergence {R ε:ℝ} (hR:0 ≤ R) (hε:0 < ε) :
    ∀ᶠκ:ℝ in atTop,∀x:E,‖x‖ ≤ R →
      profilePairC2Distance (globalSolution (massRatioParameter globalSolution κ))
        lowerEndpointSolution x < ε := by
  let C := Real.exp (2*R^2)*(R+6)
  have hC : 0 < C := by dsimp only [C]; positivity
  have ht := actual_mass_ratio_parameter_atTop globalSolution
  have hsmall := (Metric.tendsto_nhds.mp ht) (ε/C) (div_pos hε hC)
  filter_upwards [eventually_ge_atTop (1:ℝ),hsmall] with κ hκ hnear
  intro x hx
  have hs := (prescribed_ratio_profile_order hκ (by norm_num : (0:ℝ)≤0)).1
  have hS : -shootingEndpoint globalSolution ≤ 0 :=
    neg_nonpos.mpr (finite_mass_parameters_interval globalSolution).1.le
  have hh := nonpositive_parameter_planar_C2_bound
    (globalSolution (massRatioParameter globalSolution κ)) lowerEndpointSolution hs hS hR x hx
  rw [Real.dist_eq] at hnear
  apply hh.trans_lt
  simpa only [C,mul_comm] using (lt_div_iff₀ hC).mp hnear

end RadialShooting.ProfileEndpoints
