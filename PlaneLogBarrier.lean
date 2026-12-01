import RadialLaplacian
import DifferentialGeometry.Analysis.Elliptic.Euclidean.MaximumPrinciple
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter InnerProductSpace
open scoped Topology
noncomputable section

namespace PlaneLiouville

abbrev Plane := RadialLaplacian.Plane

theorem laplacian_translate (f : Plane → ℝ) (a x : Plane) :
    Laplacian.laplacian (fun y => f (y-a)) x=Laplacian.laplacian f (x-a) := by
  simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ),
    iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  have hd : fderiv ℝ (fun y => f (y-a)) = fun y => fderiv ℝ f (y-a) := by
    funext y
    exact fderiv_comp_sub a
  rw [hd]
  simp only [fderiv_comp_sub]

theorem log_norm_C2 {a x : Plane} (hx : x ≠ a) :
    ContDiffAt ℝ 2 (fun y => Real.log ‖y-a‖) x := by
  have hn : x-a ≠ 0 := sub_ne_zero.mpr hx
  exact ((contDiffAt_norm ℝ hn).comp x (contDiffAt_id.sub contDiffAt_const)).log
    (norm_ne_zero_iff.mpr hn)

theorem laplacian_log_norm {a x : Plane} (hx : x ≠ a) :
    Laplacian.laplacian (fun y => Real.log ‖y-a‖) x=0 := by
  rw [laplacian_translate (fun y : Plane => Real.log ‖y‖) a x]
  have hn : x-a ≠ 0 := sub_ne_zero.mpr hx
  have hr : ‖x-a‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  rw [RadialLaplacian.laplacian_radial hn (Real.contDiffAt_log.mpr hr)]
  simp only [Real.deriv_log]
  have he : deriv Real.log = (fun r : ℝ => r⁻¹) := funext Real.deriv_log
  rw [he,deriv_inv]
  field_simp
  ring

def logBarrier (a : Plane) (c eps delta : ℝ) (x : Plane) : ℝ :=
  c+eps*(Real.log ‖x-a‖-Real.log delta)

theorem logBarrier_C2 {a x : Plane} (hx : x ≠ a) (c eps delta : ℝ) :
    ContDiffAt ℝ 2 (logBarrier a c eps delta) x := by
  exact contDiffAt_const.add (contDiffAt_const.mul ((log_norm_C2 hx).sub contDiffAt_const))

theorem laplacian_logBarrier {a x : Plane} (hx : x ≠ a) (c eps delta : ℝ) :
    Laplacian.laplacian (logBarrier a c eps delta) x=0 := by
  have hlog := log_norm_C2 hx
  have hsub := hlog.sub (contDiffAt_const (c:=Real.log delta))
  change Laplacian.laplacian ((fun _ : Plane => c)+
    (fun y : Plane => eps*(Real.log ‖y-a‖-Real.log delta))) x=0
  have hc : ContDiffAt ℝ 2 (fun _ : Plane => c) x := contDiffAt_const
  have hscale : Laplacian.laplacian (fun y : Plane => eps*(Real.log ‖y-a‖-Real.log delta)) x =
      eps*Laplacian.laplacian (fun y : Plane => Real.log ‖y-a‖-Real.log delta) x :=
    laplacian_smul eps hsub
  rw [hc.laplacian_add (contDiffAt_const.mul hsub),laplacian_const,Pi.zero_apply,zero_add,hscale]
  have hh := hlog.laplacian_sub (contDiffAt_const (c:=Real.log delta))
  change Laplacian.laplacian (fun y : Plane => Real.log ‖y-a‖-Real.log delta) x = _ at hh
  rw [hh,laplacian_const,Pi.zero_apply,laplacian_log_norm hx]
  simp

end PlaneLiouville

#print axioms PlaneLiouville.laplacian_translate
#print axioms PlaneLiouville.log_norm_C2
#print axioms PlaneLiouville.laplacian_log_norm
#print axioms PlaneLiouville.logBarrier_C2
#print axioms PlaneLiouville.laplacian_logBarrier


