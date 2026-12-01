import PaperAnnulusAxisGradient
import Mathlib.MeasureTheory.Integral.CircleIntegral

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness
local notation "E" => PlanarPDE.Plane
local notation "X" => Fin 1→E
private abbrev J:=Complex.orthonormalBasisOneI.repr

def rotatedCenter (θ:ℝ) (ξ:X):X:=fun i=>planeRotation θ (ξ i)

def rotationTangent (ξ:X):X:=fun i=>J (Complex.I*J.symm (ξ i))

theorem rotationTangent_ne {ξ:X} (hx:0<‖ξ 0‖):rotationTangent ξ≠0:=by
  intro h
  have H:=congrArg (fun v:X=>J.symm (v 0)) h
  change J.symm (J (Complex.I*J.symm (ξ 0)))=J.symm 0 at H
  rw [J.symm_apply_apply,map_zero] at H
  have hn:J.symm (ξ 0)≠0:=by intro he;exact (norm_pos_iff.mp hx) (J.symm.map_eq_zero_iff.mp he)
  exact (mul_ne_zero Complex.I_ne_zero hn) H

theorem rotatedCenter_zero (ξ:X):rotatedCenter 0 ξ=ξ:=funext (fun _=>planeRotation_zero _)

theorem rotatedCenter_hasDerivAt (ξ:X):
    HasDerivAt (fun θ=>rotatedCenter θ ξ) (rotationTangent ξ) 0:=by
  apply hasDerivAt_pi.mpr
  intro i
  have h:HasDerivAt (fun θ=>circleMap 0 1 θ*J.symm (ξ i)) (Complex.I*J.symm (ξ i)) 0:=by
    simpa [circleMap] using (hasDerivAt_circleMap 0 1 0).mul_const (J.symm (ξ i))
  have hh:=J.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
  simpa [rotationTangent,rotatedCenter,planeRotation,rotation_apply,Circle.coe_exp,circleMap,Function.comp_def] using hh

theorem rotation_of_axis (ξ:X):∃θ:ℝ,rotatedCenter θ (polygon ‖ξ 0‖)=ξ:=by
  let z:=J.symm (ξ 0)
  use Complex.arg z
  funext i
  rw [Subsingleton.elim i 0]
  apply J.symm.injective
  change J.symm (planeRotation _ (‖ξ 0‖ • polygonDirection (0:Fin 1)))=z
  rw [polygonDirection_zero,map_smul]
  simp only [planeRotation,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply,
    map_smul,rotation_apply,Circle.coe_exp,mul_one]
  change (‖ξ 0‖:ℂ)*Complex.exp ((Complex.arg z:ℂ)*Complex.I)=z
  have hn:‖ξ 0‖=‖z‖:=(J.symm.norm_map _).symm
  rw [hn]
  exact Complex.norm_mul_exp_arg_mul_I z

end PlanarArxiv.AnnularGreen
