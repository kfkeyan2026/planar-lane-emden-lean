import EndpointRadialPlanar
import RadialPlanarNondegeneracy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace EndpointRadial

abbrev Plane := RadialLaplacian.Plane

theorem even_hasDerivAt_zero {f : ℝ → ℝ} {d : ℝ}
    (he : ∀ r, f (-r)=f r) (hd : HasDerivAt f d 0) : d=0 := by
  have hn : HasDerivAt (fun r : ℝ => f (-r)) (-d) 0 := by
    have hd2 : HasDerivAt f d ((-id) (0:ℝ)) := by simpa using hd
    convert! hd2.comp 0 ((hasDerivAt_id (0:ℝ)).neg) using 1
    simp
  have hf : (fun r : ℝ => f (-r))=f := funext he
  rw [hf] at hn
  linarith [hd.unique hn]

/-- The actual entire C2 radial PDE class; no radial ODE or central slope
is included as an assumption. -/
structure PlanarSolution (tau : ℝ) where
  z : Plane → ℝ
  w : Plane → ℝ
  smooth_z : ContDiff ℝ 2 z
  smooth_w : ContDiff ℝ 2 w
  radial_z : EntireRadial z
  radial_w : EntireRadial w
  equation_z : ∀ x, -Laplacian.laplacian z x=Real.exp (w x)
  equation_w : ∀ x, -Laplacian.laplacian w x=tau*Real.exp (z x)
  initial_z : z 0=0
  initial_w : w 0=0

def Solution.toPlanar {tau : ℝ} (sol : Solution tau) (htau : 0 ≤ tau) : PlanarSolution tau where
  z := fun x => sol.z ‖x‖
  w := fun x => sol.w ‖x‖
  smooth_z := (sol.planar_contDiff_two htau).1
  smooth_w := (sol.planar_contDiff_two htau).2
  radial_z := fun x y h => congrArg sol.z h
  radial_w := fun x y h => congrArg sol.w h
  equation_z := fun x => (sol.planar_equations htau x).1
  equation_w := fun x => (sol.planar_equations htau x).2
  initial_z := by simpa only [norm_zero] using sol.initial_z
  initial_w := by simpa only [norm_zero] using sol.initial_w

def PlanarSolution.toRadial {tau : ℝ} (sol : PlanarSolution tau) : Solution tau := by
  let e : Plane := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he : ‖e‖=1 := by simp [e]
  have hcZ : ∀ r ≥ 0, ContDiffAt ℝ 2 (rayProfile sol.z e) r :=
    fun r _ => sol.smooth_z.contDiffAt.comp r (by fun_prop)
  have hcW : ∀ r ≥ 0, ContDiffAt ℝ 2 (rayProfile sol.w e) r :=
    fun r _ => sol.smooth_w.contDiffAt.comp r (by fun_prop)
  refine { z := rayProfile sol.z e
           w := rayProfile sol.w e
           dz := deriv (rayProfile sol.z e)
           dw := deriv (rayProfile sol.w e)
           equation_z := ?_
           equation_w := ?_
           initial_z := by simpa [rayProfile] using sol.initial_z
           initial_w := by simpa [rayProfile] using sol.initial_w
           initial_dz := ?_
           initial_dw := ?_ }
  · apply regularEquation_of_classical hcZ
      ((Real.continuous_exp.comp_continuousOn
        (fun r hr => (hcW r hr).continuousAt.continuousWithinAt)).neg)
    intro r hr
    have hh := entire_radial_ode_of_pde he (fun x => sol.smooth_z.contDiffAt) sol.radial_z
      (f:=fun t => Real.exp (rayProfile sol.w e t)) (fun x => ?_) hr
    · dsimp [Function.comp_def] at *
      linarith
    · rw [sol.equation_z x,entire_radial_eq_ray sol.radial_w he x]
  · apply regularEquation_of_classical hcW
      ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        (fun r hr => (hcZ r hr).continuousAt.continuousWithinAt))).neg)
    intro r hr
    have hh := entire_radial_ode_of_pde he (fun x => sol.smooth_w.contDiffAt) sol.radial_w
      (f:=fun t => tau*Real.exp (rayProfile sol.z e t)) (fun x => ?_) hr
    · dsimp [Function.comp_def] at *
      linarith
    · rw [sol.equation_w x,entire_radial_eq_ray sol.radial_z he x]
  · apply even_hasDerivAt_zero _ ((hcZ 0 le_rfl).differentiableAt (by norm_num)).hasDerivAt
    intro r
    exact sol.radial_z _ _ (by simp [norm_smul])
  · apply even_hasDerivAt_zero _ ((hcW 0 le_rfl).differentiableAt (by norm_num)).hasDerivAt
    intro r
    exact sol.radial_w _ _ (by simp [norm_smul])

theorem planar_solution_unique {tau : ℝ} (htau : 0 ≤ tau) (a b : PlanarSolution tau) :
    ∀ x, a.z x=b.z x ∧ a.w x=b.w x := by
  let e : Plane := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he : ‖e‖=1 := by simp [e]
  intro x
  have hh := solution_unique htau a.toRadial b.toRadial ‖x‖ (norm_nonneg x)
  change rayProfile a.z e ‖x‖=rayProfile b.z e ‖x‖ ∧
    rayProfile a.w e ‖x‖=rayProfile b.w e ‖x‖ at hh
  rw [←entire_radial_eq_ray a.radial_z he x,←entire_radial_eq_ray b.radial_z he x,
    ←entire_radial_eq_ray a.radial_w he x,←entire_radial_eq_ray b.radial_w he x] at hh
  exact hh

end EndpointRadial

#print axioms EndpointRadial.even_hasDerivAt_zero
#print axioms EndpointRadial.Solution.toPlanar
#print axioms EndpointRadial.PlanarSolution.toRadial
#print axioms EndpointRadial.planar_solution_unique



