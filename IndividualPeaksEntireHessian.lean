import CentersMatchedProfileC2

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric RadialShooting
open scoped Topology ContDiff
namespace RadialPower.IndividualPeaks
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem constant_massHessian (c : ℝ) (x : Plane) :
    massHessian (fun _ => c) x =
      (c/2) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ) := by
  have hq : ∀r≥0, |c-c| ≤ (0:ℝ)*r^2 := by intros; simp
  have havg (r:ℝ) : massAverage (fun _=>c) r=c/2 := by
    have hh:=massAverage_quadratic_remainder (f:=fun _=>c) continuousOn_const hq r
    apply sub_eq_zero.mp
    exact abs_eq_zero.mp (le_antisymm (by simpa only [zero_mul,zero_div] using hh) (abs_nonneg _))
  have hslope (r:ℝ) (hr:0≤r) : massAverageSlope (fun _=>c) r=0 := by
    have hh:=massAverageSlope_bound (f:=fun _=>c) continuousOn_const hq hr
    exact abs_eq_zero.mp (le_antisymm (by simpa only [mul_zero,zero_div,zero_mul] using hh) (abs_nonneg _))
  simp only [massHessian,radialDerivative,hslope _ (norm_nonneg x),zero_div,
    zero_smul,ContinuousLinearMap.zero_smulRight,zero_add,havg]

/-- A quadratic source remainder controls the actual planar Hessian,
including the center, relative to its exact scalar central Hessian. -/
theorem radial_hessian_center_bound {w dw f:ℝ→ℝ}
    (h:RegularEquation w dw f) (hd0:dw 0=0) {M:ℝ} (hM:0≤M)
    (hq:∀r≥0,|f r-f 0|≤M*r^2) (x:Plane) :
    ‖fderiv ℝ (fderiv ℝ (fun y:Plane=>w ‖y‖)) x-
      (f 0/2) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ)‖ ≤
        5*M*‖x‖^2/2 := by
  rw [h.radial_hessian hd0 hq]
  change ‖massHessian f x-(f 0/2) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ)‖≤_
  rw [←constant_massHessian (f 0) x]
  have hb : ∀r∈Icc 0 ‖x‖, |f r-f 0|≤M*‖x‖^2 := by
    intro r hr
    exact (hq r hr.1).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.1 hr.2 2) hM)
  have hh:=massHessian_difference_bound h.continuous_source
    (g:=fun _=>f 0) continuousOn_const
    (show 0≤M*‖x‖^2 by positivity) (norm_nonneg x) hb (le_refl ‖x‖)
  convert hh using 1
  ring

/-- The actual entire profiles have uniformly quadratic Hessian variation
from the exact central negative scalar operators. -/
theorem entire_profile_center_hessian {s S:ℝ} (a:RadialShooting.Solution s)
    (hs:s≤S) :
    ContDiff ℝ 2 (fun y:Plane=>a.u ‖y‖) ∧
    ContDiff ℝ 2 (fun y:Plane=>a.v ‖y‖) ∧
    (∀x:Plane,
      ‖fderiv ℝ (fderiv ℝ (fun y:Plane=>a.u ‖y‖)) x-
        (-(1:ℝ)/2) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ)‖+
      ‖fderiv ℝ (fderiv ℝ (fun y:Plane=>a.v ‖y‖)) x-
        (-Real.exp s/2) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ)‖ ≤
        5*Real.exp S*‖x‖^2) := by
  have hu:=a.planar_source_remainders.1
  have hv:=a.planar_source_remainders.2
  refine ⟨a.equation_u.radial_contDiff_two a.initial_du hu,
    a.equation_v.radial_contDiff_two a.initial_dv hv,?_⟩
  intro x
  have h1:=radial_hessian_center_bound a.equation_u a.initial_du (Real.exp_pos s).le hu x
  have h2:=radial_hessian_center_bound a.equation_v a.initial_dv (Real.exp_pos s).le hv x
  simp only [a.initial_v,Real.exp_zero,a.initial_u] at h1 h2
  have he:=mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs) (sq_nonneg ‖x‖)
  nlinarith only [h1,h2,he]

end RadialPower.IndividualPeaks
