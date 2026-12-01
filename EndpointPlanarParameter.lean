import EndpointRadialPlanar
import RadialPlanarJetBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace EndpointRadial

def parameterValueConstant (T R : ℝ) : ℝ := R^2*Real.exp ((1+T)*R^2)
def parameterSourceConstant (T R : ℝ) : ℝ := 1+(1+T)*parameterValueConstant T R
def parameterC2Constant (T R : ℝ) : ℝ :=
  parameterValueConstant T R+(R+5)*parameterSourceConstant T R

theorem parameter_constants_pos {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) :
    0 ≤ parameterValueConstant T R ∧ 0 < parameterSourceConstant T R ∧
      0 < parameterC2Constant T R := by
  have hv : 0 ≤ parameterValueConstant T R := by unfold parameterValueConstant; positivity
  have hs : 0 < parameterSourceConstant T R := by unfold parameterSourceConstant; positivity
  refine ⟨hv,hs,?_⟩
  unfold parameterC2Constant
  positivity

theorem source_parameter_uniform_bound {tau sigma T R : ℝ}
    (a : Solution tau) (b : Solution sigma) (htau : 0 ≤ tau) (hsigma : 0 ≤ sigma)
    (hT : tau ≤ T) (hR : 0 ≤ R) : ∀ r ∈ Icc 0 R,
    |-Real.exp (a.w r)-(-Real.exp (b.w r))| +
      |-(tau*Real.exp (a.z r))-(-(sigma*Real.exp (b.z r)))| ≤
        parameterSourceConstant T R*|tau-sigma| := by
  intro r hr
  have hp := solution_parameter_uniform_bound a b htau hsigma hT hR r hr
  change |a.z r-b.z r|+|a.w r-b.w r| ≤ parameterValueConstant T R*|tau-sigma| at hp
  have he : |Real.exp (a.w r)-Real.exp (b.w r)| ≤ |a.w r-b.w r| := by
    simpa only [Real.exp_zero,one_mul] using exp_difference_le
      (a.central_bounds htau r hr.1).2 (b.central_bounds hsigma r hr.1).2
  have hg := scaled_exp_difference (sigma:=sigma) htau
    (a.central_bounds htau r hr.1).1 (b.central_bounds hsigma r hr.1).1
  rw [neg_sub_neg,neg_sub_neg,abs_sub_comm (Real.exp (b.w r)),
    abs_sub_comm (sigma*Real.exp (b.z r))]
  have hmul := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+T by linarith)
  have htz := mul_le_mul_of_nonneg_right hT (abs_nonneg (a.z r-b.z r))
  have htw := mul_nonneg (htau.trans hT) (abs_nonneg (a.w r-b.w r))
  unfold parameterSourceConstant
  nlinarith [abs_nonneg (a.z r-b.z r)]

/-- Actual function, first Frechet derivative and second Frechet derivative
distance. Uniform convergence of this quantity is the C2 convergence on a ball. -/
def pairC2Distance {tau sigma : ℝ} (a : Solution tau) (b : Solution sigma)
    (x : RadialLaplacian.Plane) : ℝ :=
  |a.z ‖x‖-b.z ‖x‖|+|a.w ‖x‖-b.w ‖x‖| +
    ‖fderiv ℝ (fun y : RadialLaplacian.Plane => a.z ‖y‖) x-
      fderiv ℝ (fun y : RadialLaplacian.Plane => b.z ‖y‖) x‖ +
    ‖fderiv ℝ (fun y : RadialLaplacian.Plane => a.w ‖y‖) x-
      fderiv ℝ (fun y : RadialLaplacian.Plane => b.w ‖y‖) x‖ +
    ‖fderiv ℝ (fderiv ℝ (fun y : RadialLaplacian.Plane => a.z ‖y‖)) x-
      fderiv ℝ (fderiv ℝ (fun y : RadialLaplacian.Plane => b.z ‖y‖)) x‖ +
    ‖fderiv ℝ (fderiv ℝ (fun y : RadialLaplacian.Plane => a.w ‖y‖)) x-
      fderiv ℝ (fderiv ℝ (fun y : RadialLaplacian.Plane => b.w ‖y‖)) x‖

theorem planar_C2_parameter_uniform_bound {tau sigma T R : ℝ}
    (a : Solution tau) (b : Solution sigma) (htau : 0 ≤ tau) (hsigma : 0 ≤ sigma)
    (hT : tau ≤ T) (hR : 0 ≤ R) : ∀ x : RadialLaplacian.Plane, ‖x‖ ≤ R →
      pairC2Distance a b x ≤ parameterC2Constant T R*|tau-sigma| := by
  let H := parameterSourceConstant T R*|tau-sigma|
  have hH : 0 ≤ H := mul_nonneg (parameter_constants_pos (htau.trans hT) hR).2.1.le (abs_nonneg _)
  have hU : ∀ r ∈ Icc 0 R, |-Real.exp (a.w r)-(-Real.exp (b.w r))| ≤ H := by
    intro r hr
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans
      (source_parameter_uniform_bound a b htau hsigma hT hR r hr)
  have hV : ∀ r ∈ Icc 0 R, |-(tau*Real.exp (a.z r))-(-(sigma*Real.exp (b.z r)))| ≤ H := by
    intro r hr
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans
      (source_parameter_uniform_bound a b htau hsigma hT hR r hr)
  intro x hx
  have hval := solution_parameter_uniform_bound a b htau hsigma hT hR ‖x‖ ⟨norm_nonneg x,hx⟩
  have hdu := a.equation_z.planar_gradient_difference_bound b.equation_z a.initial_dz b.initial_dz hR hU hx
  have hdv := a.equation_w.planar_gradient_difference_bound b.equation_w a.initial_dw b.initial_dw hR hV hx
  have hhu := a.equation_z.planar_hessian_difference_bound b.equation_z a.initial_dz b.initial_dz
    (a.source_quadratic_remainders htau).1 (b.source_quadratic_remainders hsigma).1 hH hR hU hx
  have hhv := a.equation_w.planar_hessian_difference_bound b.equation_w a.initial_dw b.initial_dw
    (a.source_quadratic_remainders htau).2 (b.source_quadratic_remainders hsigma).2 hH hR hV hx
  have hbound := mul_le_mul_of_nonneg_left hx hH
  dsimp [pairC2Distance,parameterC2Constant,parameterValueConstant,H] at *
  nlinarith

theorem planar_C2_parameter_continuity {tau R eps : ℝ} (htau : 0 ≤ tau)
    (hR : 0 ≤ R) (heps : 0 < eps) :
    ∃ delta > 0, ∀ sigma (hsigma : 0 ≤ sigma), |tau-sigma| < delta →
      ∀ x : RadialLaplacian.Plane, ‖x‖ ≤ R →
        pairC2Distance (globalSolution tau htau) (globalSolution sigma hsigma) x < eps := by
  let C := parameterC2Constant tau R
  have hC : 0 < C := (parameter_constants_pos htau hR).2.2
  refine ⟨eps/C,div_pos heps hC,?_⟩
  intro sigma hsigma hs x hx
  have hh := planar_C2_parameter_uniform_bound (globalSolution tau htau) (globalSolution sigma hsigma)
    htau hsigma le_rfl hR x hx
  have hlt := (lt_div_iff₀ hC).mp hs
  exact hh.trans_lt (by simpa only [mul_comm] using hlt)

end EndpointRadial

#print axioms EndpointRadial.parameter_constants_pos
#print axioms EndpointRadial.source_parameter_uniform_bound
#print axioms EndpointRadial.planar_C2_parameter_uniform_bound
#print axioms EndpointRadial.planar_C2_parameter_continuity
