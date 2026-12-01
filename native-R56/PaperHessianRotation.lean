import PaperSchurSquare

set_option linter.deprecated false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open ContinuousLinearMap
namespace PlanarArxiv.ProjectedSchur
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def rotationMap (a : ℝ) : (H × H) →ₗ[ℝ] (H × H) :=
  LinearMap.prod (a • (LinearMap.fst ℝ H H+LinearMap.snd ℝ H H))
    (a • (LinearMap.fst ℝ H H-LinearMap.snd ℝ H H))

theorem rotationMap_involutive {a : ℝ} (ha : 2*a^2=1) :
    Function.Involutive (rotationMap (H := H) a) := by
  rintro ⟨f,g⟩
  apply Prod.ext
  · change a • (a • (f+g)+a • (f-g))=f
    calc
      _ = (2*a^2) • f := by module
      _ = f := by rw [ha,one_smul]
  · change a • (a • (f+g)-a • (f-g))=g
    calc
      _ = (2*a^2) • g := by module
      _ = g := by rw [ha,one_smul]

def normalizedRotation : (H × H) ≃ₗ[ℝ] (H × H) where
  toLinearMap := rotationMap (1/Real.sqrt 2)
  invFun := rotationMap (1/Real.sqrt 2)
  left_inv := rotationMap_involutive (by norm_num [div_pow,Real.sq_sqrt])
  right_inv := rotationMap_involutive (by norm_num [div_pow,Real.sq_sqrt])

def physicalHessian (A B : H →L[ℝ] H) (z : H × H) : ℝ :=
  2*inner ℝ z.1 z.2-inner ℝ (B z.1) z.1-inner ℝ (A z.2) z.2

theorem physical_hessian_rotation [CompleteSpace H] (A B : H →L[ℝ] H)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (s t : H) :
    physicalHessian A B (normalizedRotation (s,t)) =
      rotatedHessian ((1/2:ℝ) • (A+B)) ((1/2:ℝ) • (B-A)) s t := by
  let a : ℝ := 1/Real.sqrt 2
  have ha : a^2=1/2 := by dsimp [a]; norm_num [div_pow,Real.sq_sqrt]
  have hsymA : inner ℝ (A t) s=inner ℝ (A s) t := by
    rw [show inner ℝ (A t) s=inner ℝ t (A s) from hA.isSymmetric t s]
    exact real_inner_comm (A s) t
  have hsymB : inner ℝ (B t) s=inner ℝ (B s) t := by
    rw [show inner ℝ (B t) s=inner ℝ t (B s) from hB.isSymmetric t s]
    exact real_inner_comm (B s) t
  have hsym : inner ℝ t s=inner ℝ s t := real_inner_comm s t
  change 2*inner ℝ (a • (s+t)) (a • (s-t))-
      inner ℝ (B (a • (s+t))) (a • (s+t))-
      inner ℝ (A (a • (s-t))) (a • (s-t))=_
  simp only [rotatedHessian,map_smul,map_add,map_sub,smul_apply,add_apply,sub_apply,
    inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    RCLike.conj_to_real,hsymA,hsymB,hsym]
  ring_nf
  simp only [ha]
  ring

theorem negativeDimensions_equiv {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) (q : F → ℝ) (hq : q 0=0) :
    PaperRelativeIndex.negativeDimensions (q ∘ e)=PaperRelativeIndex.negativeDimensions q := by
  apply Set.Subset.antisymm
  · exact PaperRelativeIndex.negativeDimensions_subset_of_le _ _ e.toLinearMap hq (fun _ => le_rfl)
  · apply PaperRelativeIndex.negativeDimensions_subset_of_le _ _ e.symm.toLinearMap
    · simp [hq]
    · intro x
      simp only [Function.comp_apply,LinearEquiv.coe_coe,e.apply_symm_apply,le_refl]

theorem physical_hessian_negativeDimensions [CompleteSpace H] (A B : H →L[ℝ] H)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    PaperRelativeIndex.negativeDimensions (physicalHessian A B)=
      PaperRelativeIndex.negativeDimensions (fun z : H × H =>
        rotatedHessian ((1/2:ℝ) • (A+B)) ((1/2:ℝ) • (B-A)) z.1 z.2) := by
  have he := negativeDimensions_equiv (normalizedRotation (H := H)) (physicalHessian A B)
    (by simp [physicalHessian])
  rw [←he]
  congr 1
  funext z
  exact physical_hessian_rotation A B hA hB z.1 z.2

end PlanarArxiv.ProjectedSchur
