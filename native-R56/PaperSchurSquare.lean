import PaperProjectedSchur

set_option linter.deprecated false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Filter ContinuousLinearMap
open scoped Topology
namespace PlanarArxiv.ProjectedSchur
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem positive_inverse_eq (C : H →L[ℝ] H) (hC : ∀ x, 0 ≤ inner ℝ (C x) x) :
    Ring.inverse (1+C)=(positiveEquiv C hC).symm.toContinuousLinearMap := by
  rw [←positiveEquiv_unit C hC,Ring.inverse_unit]
  rfl

theorem positive_inverse_equation (C : H →L[ℝ] H)
    (hC : ∀ x, 0 ≤ inner ℝ (C x) x) (y : H) :
    Ring.inverse (1+C) y+C (Ring.inverse (1+C) y)=y := by
  rw [positive_inverse_eq C hC]
  change (positiveEquiv C hC).symm y+C ((positiveEquiv C hC).symm y)=y
  simpa only [positiveEquiv_apply] using (positiveEquiv C hC).apply_symm_apply y

def rotatedHessian (C D : H →L[ℝ] H) (s t : H) : ℝ :=
  inner ℝ s s-inner ℝ (C s) s-inner ℝ t t-inner ℝ (C t) t-2*inner ℝ (D s) t

theorem schur_square_completion (C D : H →L[ℝ] H)
    (hCs : IsSelfAdjoint C) (hDs : IsSelfAdjoint D)
    (hC : ∀ x, 0 ≤ inner ℝ (C x) x) (s t : H) :
    rotatedHessian C D s t = inner ℝ (schur C D s) s-
      inner ℝ ((1+C) (t+Ring.inverse (1+C) (D s))) (t+Ring.inverse (1+C) (D s)) := by
  let z := Ring.inverse (1+C) (D s)
  have he : z+C z=D s := positive_inverse_equation C hC (D s)
  have hzt := congrArg (fun x => inner ℝ x t) he
  have hzz := congrArg (fun x => inner ℝ x z) he
  have hsymC : inner ℝ (C t) z=inner ℝ t (C z) := hCs.isSymmetric t z
  have hsymD : inner ℝ (D z) s=inner ℝ z (D s) := hDs.isSymmetric z s
  rw [inner_add_left] at hzt hzz
  have hcommzt : inner ℝ t z=inner ℝ z t := real_inner_comm z t
  have hcommC : inner ℝ t (C z)=inner ℝ (C z) t := real_inner_comm (C z) t
  have hcommD : inner ℝ z (D s)=inner ℝ (D s) z := real_inner_comm (D s) z
  change _=inner ℝ (s-C s+D z) s-inner ℝ (t+z+C (t+z)) (t+z)
  simp only [rotatedHessian,inner_add_left,inner_sub_left,map_add,inner_add_right]
  linarith only [hzt,hzz,hsymC,hsymD,hcommzt,hcommC,hcommD]

omit [CompleteSpace H] in
theorem positive_form_strict (C : H →L[ℝ] H)
    (hC : ∀ x, 0 ≤ inner ℝ (C x) x) {x : H} (hx : x ≠ 0) :
    0 < inner ℝ ((1+C) x) x := by
  change 0 < inner ℝ (x+C x) x
  rw [inner_add_left,real_inner_self_eq_norm_sq]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hx)) (hC x)

theorem projected_inverse_mem (U : Submodule ℝ H) [CompleteSpace U]
    (C D : H →L[ℝ] H) (hC : ∀ x, 0 ≤ inner ℝ (C x) x) (s : H) :
    Ring.inverse (1+compression U C) (compression U D s) ∈ U := by
  let z := Ring.inverse (1+compression U C) (compression U D s)
  have he := positive_inverse_equation (compression U C) (compression_nonneg U C hC)
    (compression U D s)
  have hz : z=compression U D s-compression U C z := by
    change z+compression U C z=compression U D s at he
    exact eq_sub_of_add_eq he
  change z ∈ U
  rw [hz]
  exact U.sub_mem (U.starProjection_apply_mem _) (U.starProjection_apply_mem _)

def finiteShift (U : Submodule ℝ H) [CompleteSpace U]
    (C D : H →L[ℝ] H) (hC : ∀ x, 0 ≤ inner ℝ (C x) x) : U →ₗ[ℝ] U :=
  LinearMap.codRestrict U
    (((Ring.inverse (1+compression U C)).comp (compression U D)).toLinearMap.comp U.subtype)
    (fun s => projected_inverse_mem U C D hC s)

theorem finite_rotated_hessian_index (U : Submodule ℝ H) [FiniteDimensional ℝ U]
    (C D : H →L[ℝ] H) (hCs : IsSelfAdjoint C) (hDs : IsSelfAdjoint D)
    (hC : ∀ x, 0 ≤ inner ℝ (C x) x) {d : ℕ}
    (hd : IsGreatest (PaperRelativeIndex.negativeDimensions (fun x : U =>
      inner ℝ (schur (compression U C) (compression U D) (x : H)) (x : H))) d) :
    IsGreatest (PaperRelativeIndex.negativeDimensions (fun z : U × U =>
      rotatedHessian (compression U C) (compression U D) z.1 z.2))
      (Module.finrank ℝ U+d) := by
  let q := fun x : U => inner ℝ (schur (compression U C) (compression U D) (x : H)) (x : H)
  let p := fun x : U => inner ℝ ((1+compression U C) (x : H)) (x : H)
  apply PaperRelativeIndex.isGreatest_negativeDimensions_galerkin q p (finiteShift U C D hC) _
    (by simp [q]) (by simp [p]) _ _ hd
  · intro x hx
    exact positive_form_strict (compression U C) (compression_nonneg U C hC)
      (fun he => hx (Subtype.ext he))
  · intro z
    exact schur_square_completion (compression U C) (compression U D)
      (compression_selfAdjoint U C hCs) (compression_selfAdjoint U D hDs)
      (compression_nonneg U C hC) z.1 z.2

end PlanarArxiv.ProjectedSchur
