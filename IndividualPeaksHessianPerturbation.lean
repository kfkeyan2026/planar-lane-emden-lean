import IndividualPeaksEntireHessian

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Metric
open scoped ContDiff
namespace RadialPower.IndividualPeaks
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The true second-jet norm controls the operator Hessian difference. -/
theorem hessian_difference_le_second_error {f g:Plane→ℝ} {x:Plane}
    (hf:ContDiffAt ℝ 2 f x) (hg:ContDiffAt ℝ 2 g x) :
    ‖fderiv ℝ (fderiv ℝ f) x-fderiv ℝ (fderiv ℝ g) x‖≤
      ‖iteratedFDeriv ℝ 2 (fun y=>f y-g y) x‖ := by
  rw [fun_iteratedFDeriv_sub_apply hf hg]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg v))
  intro w
  have hh:=(iteratedFDeriv ℝ 2 f x-iteratedFDeriv ℝ 2 g x).le_opNorm ![v,w]
  simpa only [sub_apply,iteratedFDeriv_two_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Fin.prod_univ_two,mul_assoc] using hh

/-- Operator closeness to a negative scalar inner-product form gives
actual uniform negative definiteness. -/
theorem hessian_negative_of_operator_error
    {H:Plane→L[ℝ] Plane→L[ℝ] ℝ} {b c:ℝ}
    (hb:2*c≤b)
    (he:‖H-(-b) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ)‖≤c) :
    ∀v:Plane,(H v) v≤-c*‖v‖^2 := by
  intro v
  have hh:=((H-(-b) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ)) v).le_opNorm v
  have ho:‖(H-(-b) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ)) v‖≤c*‖v‖:=by
    calc
      _≤‖H-(-b) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ)‖*‖v‖:=
        (H-(-b) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ)).le_opNorm v
      _≤c*‖v‖:=mul_le_mul_of_nonneg_right he (norm_nonneg v)
  have ha:|(H v) v+b*‖v‖^2|≤(c*‖v‖)*‖v‖:=by
    have hh':=hh.trans (mul_le_mul_of_nonneg_right ho (norm_nonneg v))
    change |(H v) v-(-b)*inner ℝ v v|≤(c*‖v‖)*‖v‖ at hh'
    simpa only [real_inner_self_eq_norm_sq,neg_mul,sub_neg_eq_add] using hh'
  have hh':=(le_abs_self ((H v) v+b*‖v‖^2)).trans ha
  nlinarith only [hh',mul_le_mul_of_nonneg_right hb (sq_nonneg ‖v‖)]

end RadialPower.IndividualPeaks
