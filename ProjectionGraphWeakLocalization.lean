import ProjectionGraphWeakPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section

namespace RadialPower.ProjectionBoundaryGeometry

/-- The literal graph-coefficient weak equation, with both integrands required
to be truly integrable for every smooth compactly supported test. -/
def GraphWeakEquation (S : Set EuclideanPlane) (a f : EuclideanPlane → ℝ)
    (G : EuclideanPlane → EuclideanPlane) : Prop :=
  ∀ φ : EuclideanPlane → ℝ, DeGiorgi.IsSmoothTestOn S φ →
    IntegrableOn (fun x => f x*φ x) S ∧
    IntegrableOn (fun x => euclideanGraphEnergy (a x) (G x) (DeGiorgi.smoothGradField φ x)) S ∧
    (∫ x in S, euclideanGraphEnergy (a x) (G x) (DeGiorgi.smoothGradField φ x)) =
      ∫ x in S, f x*φ x

theorem GraphWeakEquation.restrict {S T : Set EuclideanPlane}
    (hS : IsOpen S) (hsub : T ⊆ S) {a f : EuclideanPlane → ℝ}
    {G : EuclideanPlane → EuclideanPlane} (heq : GraphWeakEquation S a f G) :
    GraphWeakEquation T a f G := by
  intro φ hφ
  have hφS : DeGiorgi.IsSmoothTestOn S φ := ⟨hφ.1,hφ.2.1,hφ.2.2.trans hsub⟩
  obtain ⟨hf,hE,h⟩ := heq φ hφS
  refine ⟨hf.mono_set hsub,hE.mono_set hsub,?_⟩
  have hF : (∫ x in S, f x*φ x) = ∫ x in T, f x*φ x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS.measurableSet hsub
    intro x hx
    have hn : x ∉ tsupport φ := fun hy => hx.2 (hφ.2.2 hy)
    rw [image_eq_zero_of_notMem_tsupport hn,mul_zero]
  have hE' : (∫ x in S, euclideanGraphEnergy (a x) (G x) (DeGiorgi.smoothGradField φ x)) =
      ∫ x in T, euclideanGraphEnergy (a x) (G x) (DeGiorgi.smoothGradField φ x) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS.measurableSet hsub
    intro x hx
    have hn : x ∉ tsupport φ := fun hy => hx.2 (hφ.2.2 hy)
    have hd : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hn
    simp [euclideanGraphEnergy,DeGiorgi.smoothGradField,hd]
  rw [hE',hF] at h
  exact h

theorem GraphWeakEquation.congr_on {S : Set EuclideanPlane} (hS : IsOpen S)
    {a b f g : EuclideanPlane → ℝ} {G H : EuclideanPlane → EuclideanPlane}
    (heq : GraphWeakEquation S a f G) (hab : EqOn a b S) (hfg : EqOn f g S)
    (hGH : EqOn G H S) : GraphWeakEquation S b g H := by
  intro φ hφ
  obtain ⟨hf,hE,h⟩ := heq φ hφ
  have heF : (fun x => f x*φ x) =ᵐ[volume.restrict S] (fun x => g x*φ x) := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    rw [hfg hx]
  have heE : (fun x => euclideanGraphEnergy (a x) (G x) (DeGiorgi.smoothGradField φ x))
      =ᵐ[volume.restrict S]
      (fun x => euclideanGraphEnergy (b x) (H x) (DeGiorgi.smoothGradField φ x)) := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    rw [hab hx,hGH hx]
  exact ⟨hf.congr heF,hE.congr heE,(integral_congr_ae heE).symm.trans (h.trans (integral_congr_ae heF))⟩

end RadialPower.ProjectionBoundaryGeometry
