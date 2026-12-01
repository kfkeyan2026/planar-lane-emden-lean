import ReducedGradientNorm
import ReducedCanonicalProjectionCircleJet

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

def movingScalarGradientPair (F:ℝ→E→ℝ) (X:ℝ→E) (t:ℝ):ℝ×E:=
  (F t (X t),DeGiorgi.smoothGradField (F t) (X t))

theorem movingScalarGradientPair_hasDerivAt
    (F:ℝ→E→ℝ) (X:ℝ→E) (a:ℝ) (b:E→L[ℝ]ℝ)
    (ha:HasDerivAt (fun t=>F t (X t)) a 0)
    (hb:HasDerivAt (fun t=>fderiv ℝ (F t) (X t)) b 0) :
    HasDerivAt (movingScalarGradientPair F X)
      (a,(toDual ℝ E).symm b) 0 := by
  have hg:=((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt 0 hb
  apply (ha.prodMk hg).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun t=>by
    refine Prod.ext ?_ ?_
    · rfl
    · exact smoothGradField_eq_gradient (F t) (X t))

theorem movingScalarGradientPair_norm_add_deriv_le
    (F:ℝ→E→ℝ) (X:ℝ→E)
    (ha:HasDerivAt (fun t=>F t (X t)) (deriv (fun t=>F t (X t)) 0) 0)
    (hb:HasDerivAt (fun t=>fderiv ℝ (F t) (X t))
      (deriv (fun t=>fderiv ℝ (F t) (X t)) 0) 0) :
    ‖movingScalarGradientPair F X 0‖+‖deriv (movingScalarGradientPair F X) 0‖≤
      |F 0 (X 0)|+‖fderiv ℝ (F 0) (X 0)‖+
      |deriv (fun t=>F t (X t)) 0|+‖deriv (fun t=>fderiv ℝ (F t) (X t)) 0‖ := by
  rw [(movingScalarGradientPair_hasDerivAt F X _ _ ha hb).deriv]
  have h0:‖movingScalarGradientPair F X 0‖≤|F 0 (X 0)|+‖fderiv ℝ (F 0) (X 0)‖:=by
    rw [movingScalarGradientPair,Prod.norm_def,Real.norm_eq_abs,smoothGradField_norm_eq_fderiv]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have h1:‖(deriv (fun t=>F t (X t)) 0,(toDual ℝ E).symm (deriv (fun t=>fderiv ℝ (F t) (X t)) 0))‖≤
      |deriv (fun t=>F t (X t)) 0|+‖deriv (fun t=>fderiv ℝ (F t) (X t)) 0‖:=by
    rw [Prod.norm_def,Real.norm_eq_abs,(toDual ℝ E).symm.norm_map]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  linarith

theorem scalar_gradient_pair_sub_identity (f g:E→ℝ) (x:E) (a:ℝ)
    (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x) :
    (f x,DeGiorgi.smoothGradField f x)=
      (f x-a*g x,DeGiorgi.smoothGradField (fun y=>f y-a*g y) x)+
        a • (g x,DeGiorgi.smoothGradField g x) := by
  apply Prod.ext
  · change f x=f x-a*g x+a*g x
    ring
  · simp only [Prod.snd_add,Prod.smul_snd,smoothGradField_eq_gradient,gradient]
    rw [fderiv_fun_sub hf (hg.const_mul a),fderiv_const_mul hg a,map_sub,map_smul]
    exact (sub_add_cancel _ _).symm

end RadialPower.ReducedEquations


