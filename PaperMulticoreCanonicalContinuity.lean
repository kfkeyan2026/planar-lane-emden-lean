import PaperMulticoreHessianJets
import NonlinearProfilePlanarJets
import RadialMassRatioDerivative
import RadialShootingPlanar

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE RadialShooting RadialPower
local notation "Plane" => PlanarPDE.Plane

/-- Actual shooting solutions depend locally Lipschitz continuously on
their central parameter in all planar jets through order two, including
the origin. This uses the regular radial equation, not a formal radial
derivative at a singular coordinate. -/
theorem entire_shooting_C2_parameter_bound (S R : ℝ) (hR : 0≤R) :
    ∃C>0,∀s t:ℝ,s≤S→t≤S→∀a:RadialShooting.Solution s,∀b:RadialShooting.Solution t,
    ∀x:Plane,‖x‖≤R →
      |a.u ‖x‖-b.u ‖x‖|+|a.v ‖x‖-b.v ‖x‖|+
      ‖fderiv ℝ (fun y:Plane=>a.u ‖y‖) x-fderiv ℝ (fun y:Plane=>b.u ‖y‖) x‖+
      ‖fderiv ℝ (fun y:Plane=>a.v ‖y‖) x-fderiv ℝ (fun y:Plane=>b.v ‖y‖) x‖+
      ‖iteratedFDeriv ℝ 2 (fun y:Plane=>a.u ‖y‖) x-iteratedFDeriv ℝ 2 (fun y:Plane=>b.u ‖y‖) x‖+
      ‖iteratedFDeriv ℝ 2 (fun y:Plane=>a.v ‖y‖) x-iteratedFDeriv ℝ 2 (fun y:Plane=>b.v ‖y‖) x‖≤C*|s-t| := by
  let L := Real.exp ((1+Real.exp S)*R^2)
  let H := (1+Real.exp S)*L
  let C := L+H*(R+5)+1
  have hL : 0<L := Real.exp_pos _
  have hH : 0<H := mul_pos (by positivity) hL
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro s t hs ht a b x hx
  have hv r (hr:r∈Icc 0 R) : |a.u r-b.u r|+|a.v r-b.v r|≤L*|s-t| := by
    have hh := solution_lipschitz b a ht hs hr.1
    have hh' : Real.exp ((1+Real.exp S)*r^2)≤L := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 2) (by positivity)
    exact hh.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hh' (abs_nonneg (s-t)))
  have hsrc r (hr:r∈Icc 0 R) :
      |-Real.exp (a.v r)-(-Real.exp (b.v r))|≤H*|s-t| ∧
      |-Real.exp (a.u r)-(-Real.exp (b.u r))|≤H*|s-t| := by
    have hvb := exp_difference_le (a.decrease_and_tendsto.2.2.1 r hr.1).2
      (b.decrease_and_tendsto.2.2.1 r hr.1).2
    have hub := exp_difference_le ((a.decrease_and_tendsto.2.2.1 r hr.1).1.trans hs)
      ((b.decrease_and_tendsto.2.2.1 r hr.1).1.trans ht)
    rw [Real.exp_zero,one_mul] at hvb
    have hsum := hv r hr
    have hdu : |a.u r-b.u r|≤L*|s-t| := by linarith [abs_nonneg (a.v r-b.v r)]
    have hdv : |a.v r-b.v r|≤L*|s-t| := by linarith [abs_nonneg (a.u r-b.u r)]
    have hmul := mul_le_mul_of_nonneg_left hdu (Real.exp_pos S).le
    have hposTerm : 0≤Real.exp S*(L*|s-t|) := by positivity
    have hposBase : 0≤L*|s-t| := by positivity
    simp only [neg_sub_neg,abs_sub_comm]
    dsimp [H]
    constructor
    · nlinarith only [hvb,hdv,hposTerm]
    · nlinarith only [hub,hmul,hposBase]
  have hD1 := a.equation_u.planar_gradient_difference_bound b.equation_u a.initial_du b.initial_du hR
    (fun r hr=>(hsrc r hr).1) hx
  have hD2 := a.equation_v.planar_gradient_difference_bound b.equation_v a.initial_dv b.initial_dv hR
    (fun r hr=>(hsrc r hr).2) hx
  have hH1 := a.equation_u.planar_hessian_difference_bound b.equation_u a.initial_du b.initial_du
    a.planar_source_remainders.1 b.planar_source_remainders.1 (mul_nonneg hH.le (abs_nonneg _)) hR
    (fun r hr=>(hsrc r hr).1) hx
  have hH2 := a.equation_v.planar_hessian_difference_bound b.equation_v a.initial_dv b.initial_dv
    a.planar_source_remainders.2 b.planar_source_remainders.2 (mul_nonneg hH.le (abs_nonneg _)) hR
    (fun r hr=>(hsrc r hr).2) hx
  have hJ1 := (second_jet_difference_le_hessian (fun y:Plane=>a.u ‖y‖) (fun y:Plane=>b.u ‖y‖) x).trans hH1
  have hJ2 := (second_jet_difference_le_hessian (fun y:Plane=>a.v ‖y‖) (fun y:Plane=>b.v ‖y‖) x).trans hH2
  have hvx := hv ‖x‖ ⟨norm_nonneg x,hx⟩
  have hDR := mul_le_mul_of_nonneg_left hx (show 0≤H*|s-t|/2 by positivity)
  dsimp [C]
  nlinarith [abs_nonneg (s-t)]

end PlanarArxiv.Multicore
