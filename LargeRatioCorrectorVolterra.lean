import LargeRatioCorrectorLogarithmic

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

/-- Two genuine derivatives yield the exact Volterra identity on every
finite interval. -/
theorem second_derivative_volterra {w dw f : ℝ → ℝ}
    (hw : ∀t,HasDerivAt w (dw t) t) (hd : ∀t,HasDerivAt dw (f t) t)
    (hf : Continuous f) (T t : ℝ) :
    w t=w T+(t-T)*dw T+∫s in T..t,(t-s)*f s := by
  have hH (s : ℝ) : HasDerivAt (fun x => w x+(t-x)*dw x) ((t-s)*f s) s := by
    convert! (hw s).add (((hasDerivAt_id s).const_sub t).mul (hd s)) using 1
    simp only [id_eq]
    ring
  have hi : IntervalIntegrable (fun s => (t-s)*f s) volume T t :=
    ((continuous_const.sub continuous_id).mul hf).intervalIntegrable T t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hH s) hi
  simp only [sub_self,zero_mul,add_zero] at he
  linarith

/-- Exact log-radius Volterra formula for the actual regular radial ODE. -/
theorem regular_equation_logarithmic_volterra {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) (T t : ℝ) :
    w (Real.exp t)=w (Real.exp T)+(t-T)*(Real.exp T*dw (Real.exp T))+
      ∫s in T..t,(t-s)*(Real.exp (2*s)*f (Real.exp s)) := by
  apply second_derivative_volterra
    (fun t => (regular_equation_logarithmic_derivatives h t).1)
    (fun t => (regular_equation_logarithmic_derivatives h t).2)
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (h.continuous_source.comp_continuous Real.continuous_exp
      (fun t => (Real.exp_pos t).le))

end RadialShooting.LargeRatioCorrector
