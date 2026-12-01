import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

namespace RadialPower.ReducedEquations

open Set Filter
open scoped Topology ContDiff

theorem convex_normalized_derivative_lower_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) (F : E → E) (H : E ≃L[ℝ] E)
    (hF : ∀ x ∈ S, DifferentiableAt ℝ F x)
    (hsmall : ∀ x ∈ S,
      ‖H.symm.toContinuousLinearMap.comp (fderiv ℝ F x) -
        ContinuousLinearMap.id ℝ E‖ ≤ (1 / 2 : ℝ)) :
    (∀ x ∈ S, ∀ y ∈ S,
      (1 / 2 : ℝ) * ‖x - y‖ ≤ ‖H.symm (F x - F y)‖) ∧
      Set.InjOn F S := by
  let R : E → E := fun x => H.symm (F x) - x
  have hR : ∀ x ∈ S,
      HasFDerivWithinAt R
        (H.symm.toContinuousLinearMap.comp (fderiv ℝ F x) -
          ContinuousLinearMap.id ℝ E) S x := by
    intro x hx
    exact
      ((H.symm.toContinuousLinearMap.hasFDerivAt.comp x
        (hF x hx).hasFDerivAt).sub (hasFDerivAt_id x)).hasFDerivWithinAt
  have hbound : ∀ x ∈ S, ∀ y ∈ S,
      (1 / 2 : ℝ) * ‖x - y‖ ≤ ‖H.symm (F x - F y)‖ := by
    intro x hx y hy
    have hrem : ‖R x - R y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ :=
      Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        hR hsmall hS hy hx
    have hid : x - y = H.symm (F x - F y) - (R x - R y) := by
      simp only [R, map_sub]
      abel
    have htriangle :
        ‖x - y‖ ≤ ‖H.symm (F x - F y)‖ + ‖R x - R y‖ := by
      calc
        ‖x - y‖ = ‖H.symm (F x - F y) - (R x - R y)‖ :=
          congrArg norm hid
        _ ≤ ‖H.symm (F x - F y)‖ + ‖R x - R y‖ :=
          norm_sub_le _ _
    linarith
  refine ⟨hbound, ?_⟩
  intro x hx y hy hxy
  have h := hbound x hx y hy
  have hnorm : ‖x - y‖ = 0 := by
    have hzero : (1 / 2 : ℝ) * ‖x - y‖ ≤ 0 := by
      simpa only [hxy, sub_self, map_zero, norm_zero] using h
    have hnonneg := norm_nonneg (x - y)
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

theorem normalized_derivative_half_is_equiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (H : E ≃L[ℝ] E) (A : E →L[ℝ] E)
    (hsmall :
      ‖H.symm.toContinuousLinearMap.comp A -
        ContinuousLinearMap.id ℝ E‖ ≤ (1 / 2 : ℝ)) :
    ∃ L : E ≃L[ℝ] E, L.toContinuousLinearMap = A := by
  let T : E →L[ℝ] E := H.symm.toContinuousLinearMap.comp A
  have hnorm : ‖T - 1‖ ≤ (1 / 2 : ℝ) := hsmall
  have hlt : ‖(1 : E →L[ℝ] E) - T‖ < 1 := by
    rw [norm_sub_rev]
    exact lt_of_le_of_lt hnorm (by norm_num)
  have hunit : IsUnit T := by
    have h := isUnit_one_sub_of_norm_lt_one hlt
    simpa only [sub_sub_cancel] using h
  obtain ⟨u, hu⟩ := hunit
  refine ⟨(ContinuousLinearEquiv.ofUnit u).trans H, ?_⟩
  ext x
  change H ((u : E →L[ℝ] E) x) = A x
  rw [hu]
  change H (H.symm (A x)) = A x
  exact H.apply_symm_apply (A x)

theorem convex_C1_half_perturbation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : Set E} (hOpen : IsOpen S) (hConv : Convex ℝ S)
    (F : E → E) (H : E ≃L[ℝ] E) (hF : ContDiffOn ℝ 1 F S)
    (hsmall : ∀ x ∈ S,
      ‖H.symm.toContinuousLinearMap.comp (fderiv ℝ F x) -
        ContinuousLinearMap.id ℝ E‖ ≤ (1 / 2 : ℝ)) :
    (∀ x ∈ S, ∀ y ∈ S,
      (1 / 2 : ℝ) * ‖x - y‖ ≤ ‖H.symm (F x - F y)‖) ∧
      Set.InjOn F S ∧
      (∀ x ∈ S, ∃ L : E ≃L[ℝ] E,
        L.toContinuousLinearMap = fderiv ℝ F x) := by
  have hdiff : ∀ x ∈ S, DifferentiableAt ℝ F x := by
    intro x hx
    exact (hF.contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by norm_num)
  obtain ⟨hbound, hinj⟩ :=
    convex_normalized_derivative_lower_bound hConv F H hdiff hsmall
  refine ⟨hbound, hinj, ?_⟩
  intro x hx
  exact normalized_derivative_half_is_equiv H (fderiv ℝ F x) (hsmall x hx)

end RadialPower.ReducedEquations
