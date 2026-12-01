-- PaperTangentKernelEquiv.lean
import ConstructedNondegenerateBCFKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace PlanarArxiv.TangentKernel

section Abstract

variable {X F : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem tangent_injective
    (T : F →L[ℝ] X) (M : X →L[ℝ] F) (E : F ≃L[ℝ] F)
    (hE : ∀ t, M (T t) = E t) :
    Function.Injective T := by
  intro s t h
  apply E.injective
  rw [← hE s, ← hE t, h]

theorem reconstruct_of_mem_kernel
    (L : X →L[ℝ] X) (B T : F →L[ℝ] X) (M : X →L[ℝ] F)
    (E : F ≃L[ℝ] F) (D : F →L[ℝ] F)
    (hE : ∀ t, M (T t) = E t)
    (hT : ∀ t, L (T t) = B (D t))
    (haug : ∀ w c, L w = B c → M w = 0 → w = 0 ∧ c = 0)
    (w : LinearMap.ker L.toLinearMap) :
    D (E.symm (M (w : X))) = 0 ∧ T (E.symm (M (w : X))) = (w : X) := by
  let t := E.symm (M (w : X))
  have hw : L (w : X) = 0 := w.property
  have hEt : E t = M (w : X) := E.apply_symm_apply (M (w : X))
  have hm : M ((w : X) - T t) = 0 := by
    rw [map_sub, hE, hEt, sub_self]
  have hl : L ((w : X) - T t) = B (-(D t)) := by
    simp only [map_sub, hw, hT, map_neg, zero_sub]
  obtain ⟨hsub, hneg⟩ := haug ((w : X) - T t) (-(D t)) hl hm
  exact ⟨neg_eq_zero.mp hneg, (sub_eq_zero.mp hsub).symm⟩

/-- The abstract kernel identification used in the tangent argument for (5.9).
The augmented and tangent identities enter as hypotheses. -/
def PaperTangentKernelEquiv
    (L : X →L[ℝ] X) (B T : F →L[ℝ] X) (M : X →L[ℝ] F)
    (E : F ≃L[ℝ] F) (D : F →L[ℝ] F)
    (hE : ∀ t, M (T t) = E t)
    (hT : ∀ t, L (T t) = B (D t))
    (haug : ∀ w c, L w = B c → M w = 0 → w = 0 ∧ c = 0) :
    LinearMap.ker D.toLinearMap ≃L[ℝ] LinearMap.ker L.toLinearMap := by
  let forward : LinearMap.ker D.toLinearMap →L[ℝ] LinearMap.ker L.toLinearMap :=
    { toFun := fun t => ⟨T (t : F), by
        change L (T (t : F)) = 0
        have ht : D (t : F) = 0 := t.property
        rw [hT, ht, map_zero]⟩
      map_add' := by
        intro s t
        apply Subtype.ext
        exact T.map_add (s : F) (t : F)
      map_smul' := by
        intro r t
        apply Subtype.ext
        exact T.map_smul r (t : F)
      cont := by
        exact (T.continuous.comp continuous_subtype_val).subtype_mk _ }
  let inverse : LinearMap.ker L.toLinearMap →L[ℝ] LinearMap.ker D.toLinearMap :=
    { toFun := fun w => ⟨E.symm (M (w : X)),
        (reconstruct_of_mem_kernel L B T M E D hE hT haug w).1⟩
      map_add' := by
        intro u v
        apply Subtype.ext
        change E.symm (M ((u : X) + (v : X))) =
          E.symm (M (u : X)) + E.symm (M (v : X))
        rw [map_add, map_add]
      map_smul' := by
        intro r w
        apply Subtype.ext
        change E.symm (M (r • (w : X))) = r • E.symm (M (w : X))
        rw [map_smul, map_smul]
      cont := by
        exact (E.symm.continuous.comp
          (M.continuous.comp continuous_subtype_val)).subtype_mk _ }
  exact
    { toLinearEquiv :=
        { forward.toLinearMap with
          invFun := inverse
          left_inv := by
            intro t
            apply Subtype.ext
            change E.symm (M (T (t : F))) = (t : F)
            rw [hE, E.symm_apply_apply]
          right_inv := by
            intro w
            apply Subtype.ext
            exact (reconstruct_of_mem_kernel L B T M E D hE hT haug w).2 }
      continuous_toFun := forward.continuous
      continuous_invFun := inverse.continuous }

@[simp]
theorem PaperTangentKernelEquiv_apply
    (L : X →L[ℝ] X) (B T : F →L[ℝ] X) (M : X →L[ℝ] F)
    (E : F ≃L[ℝ] F) (D : F →L[ℝ] F)
    (hE : ∀ t, M (T t) = E t)
    (hT : ∀ t, L (T t) = B (D t))
    (haug : ∀ w c, L w = B c → M w = 0 → w = 0 ∧ c = 0)
    (t : LinearMap.ker D.toLinearMap) :
    ((PaperTangentKernelEquiv L B T M E D hE hT haug t :
      LinearMap.ker L.toLinearMap) : X) = T (t : F) :=
  rfl

@[simp]
theorem PaperTangentKernelEquiv_symm_apply
    (L : X →L[ℝ] X) (B T : F →L[ℝ] X) (M : X →L[ℝ] F)
    (E : F ≃L[ℝ] F) (D : F →L[ℝ] F)
    (hE : ∀ t, M (T t) = E t)
    (hT : ∀ t, L (T t) = B (D t))
    (haug : ∀ w c, L w = B c → M w = 0 → w = 0 ∧ c = 0)
    (w : LinearMap.ker L.toLinearMap) :
    (((PaperTangentKernelEquiv L B T M E D hE hT haug).symm w :
      LinearMap.ker D.toLinearMap) : F) = E.symm (M (w : X)) :=
  rfl

end Abstract

section BCF

open scoped Topology BoundedContinuousFunction
open RadialPower.Nondegenerate RadialPower.NonlinearFixedPoint

variable {S ι : Type*} [TopologicalSpace S] [CompactSpace S] [Fintype ι]
local notation "BCF" => S →ᵇ ℝ

/-- Kernel equivalence for the literal nonsymmetric Dirichlet residual,
given the actual augmented equivalence and the two tangent identities. -/
def bcfPaperTangentKernelEquiv
    (p q : ℝ) (hp : 1 < p) (hq : 1 < q)
    (G : BCF →L[ℝ] BCF) (I : BCF →L[ℝ] ℝ) (Q : ι → BCF) (a : BCF × BCF)
    (e : ((BCF × BCF) × (ι → ℝ)) ≃L[ℝ] ((BCF × BCF) × (ι → ℝ)))
    (he : ∀ z, e z = bcfAugmentedDerivative p q hp hq G I Q a z)
    (T : (ι → ℝ) →L[ℝ] (BCF × BCF)) (E : (ι → ℝ) ≃L[ℝ] (ι → ℝ))
    (D : (ι → ℝ) →L[ℝ] (ι → ℝ))
    (hE : ∀ t, bcfFiniteMoment I Q (T t) = E t)
    (hT : ∀ t,
      (ContinuousLinearMap.id ℝ (BCF × BCF) -
        bcfDirichletCompactPart p q hp hq G a) (T t) = bcfCommonSource G Q (D t)) :
    LinearMap.ker D.toLinearMap ≃L[ℝ]
      LinearMap.ker ((ContinuousLinearMap.id ℝ (BCF × BCF) -
        bcfDirichletCompactPart p q hp hq G a).toLinearMap) := by
  let L := ContinuousLinearMap.id ℝ (BCF × BCF) - bcfDirichletCompactPart p q hp hq G a
  have haug : ∀ w c, L w = bcfCommonSource G Q c → bcfFiniteMoment I Q w = 0 →
      w = 0 ∧ c = 0 := by
    intro w c hw hm
    have hh : e (w, c) = 0 := by
      rw [he, bcf_augmented_derivative_blocks]
      change (L w - bcfCommonSource G Q c, bcfFiniteMoment I Q w) = 0
      rw [hw, sub_self, hm]
      rfl
    have hz : (w, c) = 0 := e.injective (hh.trans e.map_zero.symm)
    exact ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩
  exact PaperTangentKernelEquiv L (bcfCommonSource G Q) T
    (bcfFiniteMoment I Q) E D hE hT haug

end «BCF»

end PlanarArxiv.TangentKernel
