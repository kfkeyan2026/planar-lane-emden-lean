import NonlinearExteriorJetData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set
open scoped ContDiff
namespace RadialPower.ReducedC1

/-- The actual bilinear Hessian norm is controlled by the second jet norm
used in the already verified uniform exterior Holder estimates. -/
theorem hessian_difference_norm_le_iterated_two {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ f) x-fderiv ℝ (fderiv ℝ f) y‖ ≤
      ‖iteratedFDeriv ℝ 2 f x-iteratedFDeriv ℝ 2 f y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg v))
  intro w
  have hh := (iteratedFDeriv ℝ 2 f x-iteratedFDeriv ℝ 2 f y).le_opNorm ![v,w]
  simpa only [sub_apply,iteratedFDeriv_two_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Fin.prod_univ_two,mul_assoc] using hh

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- No new elliptic premise: the original actual exterior second-jet
Holder bound supplies the spatial Hessian equicontinuity for interpolation. -/
theorem actual_exterior_hessian_holder {N : ℕ} {Ω : Set Plane}
    {ξ : Fin N → Plane} {r α A : ℝ} {u v : Plane → ℝ}
    (h : NonlinearFixedPoint.ActualExteriorC2Bound Ω ξ r α u v A)
    {x y : Plane} (hx : x∈Ω) (hy : y∈Ω)
    (hxf : ∀ i,r≤‖x-ξ i‖) (hyf : ∀ i,r≤‖y-ξ i‖) :
    ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖+
      ‖fderiv ℝ (fderiv ℝ v) x-fderiv ℝ (fderiv ℝ v) y‖ ≤ A*(dist x y)^α :=
  (add_le_add (hessian_difference_norm_le_iterated_two u x y)
    (hessian_difference_norm_le_iterated_two v x y)).trans
      (h.ordinary_holder x hx y hy hxf hyf 2 (by norm_num))

end RadialPower.ReducedC1
