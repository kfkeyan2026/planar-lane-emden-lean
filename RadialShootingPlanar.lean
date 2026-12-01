import RadialMassCoordinateComplete
import EndpointPlanarUniqueness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

theorem RegularEquation.sub_center_quadratic {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) {M : ℝ} (hb : ∀ r≥0, |f r|≤M)
    {r : ℝ} (hr : 0≤r) : |w r-w 0|≤M*r^2 := by
  by_cases hz : r=0
  · simp [hz]
  have hp : 0<r := lt_of_le_of_ne hr (Ne.symm hz)
  rw [h.volterra hp,add_sub_cancel_left]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := r) (C := r*M) (f := fun t => (t*Real.log (r/t))*f t) (fun t ht => ?_)
  · rw [Real.norm_eq_abs] at hi
    simpa only [sub_zero,abs_of_pos hp,show r*M*r=M*r^2 by ring] using hi
  · rw [uIoc_of_le hr] at ht
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (radial_log_kernel_bound hp ⟨ht.1.le,ht.2⟩).1]
    exact mul_le_mul (radial_kernel_le_radius hp ⟨ht.1.le,ht.2⟩)
      (hb t ht.1.le) (abs_nonneg _) hr

theorem Solution.planar_source_remainders {s : ℝ} (sol : Solution s) :
    (∀ r≥0, |-Real.exp (sol.v r)-(-Real.exp (sol.v 0))|≤Real.exp s*r^2) ∧
    (∀ r≥0, |-Real.exp (sol.u r)-(-Real.exp (sol.u 0))|≤Real.exp s*r^2) := by
  have hu (r : ℝ) (hr : 0≤r) : |sol.u r-sol.u 0|≤r^2 := by
    have hh := sol.equation_u.sub_center_quadratic (M:=1) (fun t ht => ?_) hr
    · simpa only [one_mul] using hh
    · rw [abs_neg,abs_of_pos (Real.exp_pos _)]
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (sol.decrease_and_tendsto.2.2.1 t ht).2
  have hv (r : ℝ) (hr : 0≤r) : |sol.v r-sol.v 0|≤Real.exp s*r^2 :=
    sol.equation_v.sub_center_quadratic (fun t ht => by
      rw [abs_neg,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (sol.decrease_and_tendsto.2.2.1 t ht).1) hr
  constructor
  · intro r hr
    rw [neg_sub_neg,abs_sub_comm]
    have hh := exp_difference_le (sol.decrease_and_tendsto.2.2.1 r hr).2
      (show sol.v 0≤0 by rw [sol.initial_v])
    simpa only [Real.exp_zero,one_mul] using hh.trans (by simpa only [Real.exp_zero,one_mul] using hv r hr)
  · intro r hr
    rw [neg_sub_neg,abs_sub_comm]
    exact (exp_difference_le (sol.decrease_and_tendsto.2.2.1 r hr).1
      (show sol.u 0 ≤ s by rw [sol.initial_u])).trans
      (mul_le_mul_of_nonneg_left (hu r hr) (Real.exp_pos s).le)

/-- Entire regular radial solutions in the original plane-PDE setting.
Only planar C2 regularity, radiality, and the two actual Laplacian equations
are supplied. No ODE, central slope, or mass identity is assumed. -/
structure PlanarEntireSolution where
  u : KernelPlane → ℝ
  v : KernelPlane → ℝ
  smooth_u : ContDiff ℝ 2 u
  smooth_v : ContDiff ℝ 2 v
  radial_u : EntireRadial u
  radial_v : EntireRadial v
  equation_u : ∀ x, -Laplacian.laplacian u x=Real.exp (v x)
  equation_v : ∀ x, -Laplacian.laplacian v x=Real.exp (u x)

def Solution.toPlanarEntire {s : ℝ} (sol : Solution s) : PlanarEntireSolution where
  u := fun x => sol.u ‖x‖
  v := fun x => sol.v ‖x‖
  smooth_u := sol.equation_u.radial_contDiff_two sol.initial_du sol.planar_source_remainders.1
  smooth_v := sol.equation_v.radial_contDiff_two sol.initial_dv sol.planar_source_remainders.2
  radial_u := fun _ _ h => congrArg sol.u h
  radial_v := fun _ _ h => congrArg sol.v h
  equation_u := fun x => by
    rw [sol.equation_u.radial_laplacian sol.initial_du sol.planar_source_remainders.1]
    exact neg_neg _
  equation_v := fun x => by
    rw [sol.equation_v.radial_laplacian sol.initial_dv sol.planar_source_remainders.2]
    exact neg_neg _

def PlanarEntireSolution.toRadial (sol : PlanarEntireSolution) : EntireRadialSolution := by
  let e : KernelPlane := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he : ‖e‖=1 := by simp [e]
  have hcU : ∀ r≥0, ContDiffAt ℝ 2 (rayProfile sol.u e) r :=
    fun r _ => sol.smooth_u.contDiffAt.comp r (by fun_prop)
  have hcV : ∀ r≥0, ContDiffAt ℝ 2 (rayProfile sol.v e) r :=
    fun r _ => sol.smooth_v.contDiffAt.comp r (by fun_prop)
  refine { u := rayProfile sol.u e
           v := rayProfile sol.v e
           du := deriv (rayProfile sol.u e)
           dv := deriv (rayProfile sol.v e)
           equation_u := ?_
           equation_v := ?_
           initial_du := ?_
           initial_dv := ?_ }
  · apply regularEquation_of_classical hcU
      ((Real.continuous_exp.comp_continuousOn
        (fun r hr => (hcV r hr).continuousAt.continuousWithinAt)).neg)
    intro r hr
    have hh := entire_radial_ode_of_pde he (fun x => sol.smooth_u.contDiffAt) sol.radial_u
      (f := fun t => Real.exp (rayProfile sol.v e t)) (fun x => ?_) hr
    · dsimp [Function.comp_def] at *
      linarith
    · rw [sol.equation_u x,entire_radial_eq_ray sol.radial_v he x]
  · apply regularEquation_of_classical hcV
      ((Real.continuous_exp.comp_continuousOn
        (fun r hr => (hcU r hr).continuousAt.continuousWithinAt)).neg)
    intro r hr
    have hh := entire_radial_ode_of_pde he (fun x => sol.smooth_v.contDiffAt) sol.radial_v
      (f := fun t => Real.exp (rayProfile sol.u e t)) (fun x => ?_) hr
    · dsimp [Function.comp_def] at *
      linarith
    · rw [sol.equation_v x,entire_radial_eq_ray sol.radial_u he x]
  · apply EndpointRadial.even_hasDerivAt_zero _ ((hcU 0 le_rfl).differentiableAt (by norm_num)).hasDerivAt
    intro r
    exact sol.radial_u _ _ (by simp [norm_smul])
  · apply EndpointRadial.even_hasDerivAt_zero _ ((hcV 0 le_rfl).differentiableAt (by norm_num)).hasDerivAt
    intro r
    exact sol.radial_v _ _ (by simp [norm_smul])

theorem PlanarEntireSolution.toRadial_profiles (sol : PlanarEntireSolution) (x : KernelPlane) :
    sol.toRadial.u ‖x‖=sol.u x ∧ sol.toRadial.v ‖x‖=sol.v x := by
  have he : ‖(EuclideanSpace.basisFun (Fin 2) ℝ 0)‖=1 := by simp
  exact ⟨(entire_radial_eq_ray sol.radial_u he x).symm,
    (entire_radial_eq_ray sol.radial_v he x).symm⟩

end RadialShooting

#print axioms RadialShooting.Solution.toPlanarEntire
#print axioms RadialShooting.PlanarEntireSolution.toRadial
#print axioms RadialShooting.PlanarEntireSolution.toRadial_profiles
