import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/- Algebra used in Lemma 5.25. A is the s block, B is the coupling,
   and C represents the invertible positive operator in the t block. -/
set_option autoImplicit false
namespace PlanarArxiv

section Linear
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Coordinates (s,t) of a null vector obey a scalar equation and one reconstruction formula. -/
theorem schur_kernel_iff (A B : V →ₗ[ℝ] V) (C : V ≃ₗ[ℝ] V) (s t : V) :
    (A s-B t=0 ∧ -B s-C t=0) ↔
    (A s+B (C.symm (B s))=0 ∧ t = -C.symm (B s)) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    have ht : t = -C.symm (B s) := by
      apply C.injective
      simpa using (sub_eq_zero.mp h₂).symm
    exact ⟨by simpa [ht] using h₁,ht⟩
  · rintro ⟨h,rfl⟩
    exact ⟨by simpa using h,by simp⟩

/-- A linear isomorphism of null spaces, retaining their vector-space structure. -/
noncomputable def schurKernelEquiv (A B : V →ₗ[ℝ] V) (C : V ≃ₗ[ℝ] V) :
    LinearMap.ker ((A.comp (LinearMap.fst ℝ V V) - B.comp (LinearMap.snd ℝ V V)).prod
      ((-B).comp (LinearMap.fst ℝ V V) - C.toLinearMap.comp (LinearMap.snd ℝ V V))) ≃ₗ[ℝ]
    LinearMap.ker (A + B.comp (C.symm.toLinearMap.comp B)) where
  toFun x := ⟨x.val.1, ((schur_kernel_iff A B C _ _).mp
    ⟨congrArg Prod.fst x.property, congrArg Prod.snd x.property⟩).1⟩
  invFun y := ⟨(y.val, -C.symm (B y.val)), Prod.ext
    (by
      change A y.val-B (-C.symm (B y.val))=0
      have hy : A y.val+B (C.symm (B y.val))=0 := y.property
      simpa using hy)
    (by change -B y.val-C (-C.symm (B y.val))=0; simp)⟩
  left_inv x := by
    apply Subtype.ext
    change (x.val.1, -C.symm (B x.val.1)) = x.val
    refine Prod.ext ?_ ?_
    · rfl
    exact ((schur_kernel_iff A B C _ _).mp
      ⟨congrArg Prod.fst x.property,congrArg Prod.snd x.property⟩).2.symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end Linear

section Quadratic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open scoped InnerProductSpace

/-- Completing the square before taking the Galerkin negative index. -/
theorem schur_square (C : H ≃ₗ[ℝ] H)
    (hsym : ∀ x y, ⟪C x,y⟫_ℝ = ⟪x,C y⟫_ℝ)
    (s t d : H) (A : H →ₗ[ℝ] H) :
    ⟪A s,s⟫_ℝ-2*⟪d,t⟫_ℝ-⟪C t,t⟫_ℝ =
      (⟪A s,s⟫_ℝ+⟪d,C.symm d⟫_ℝ) -
        ⟪C (t+C.symm d),t+C.symm d⟫_ℝ := by
  simp only [map_add,LinearEquiv.apply_symm_apply,inner_add_left,inner_add_right]
  rw [hsym t (C.symm d),C.apply_symm_apply,real_inner_comm t d]
  ring
end Quadratic
end PlanarArxiv
