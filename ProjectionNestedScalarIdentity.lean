import ProjectionCutoffScalarNorm
import ProjectionNestedCutoffForcing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace BigOperators
namespace RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity

theorem nested_cutoff_value_eq_ae {S T D : Set EuclideanPlane}
    (hT : IsOpen T) (hDS : D ⊆ S) {u v η : EuclideanPlane → ℝ}
    (he : EqOn v u D) (hs : tsupport η ∩ T ⊆ D) :
    (fun x => η x*S.indicator u x) =ᵐ[volume.restrict T] (fun x => η x*v x) := by
  filter_upwards [ae_restrict_mem hT.measurableSet] with x hxT
  by_cases hx : x ∈ tsupport η
  · have hxD := hs ⟨hx,hxT⟩
    rw [indicator_of_mem (hDS hxD),he hxD]
  · simp only [image_eq_zero_of_notMem_tsupport hx,zero_mul]

/-- Literal indicator localization sources reduce to the actual expanded
scalar source. The flux derivative witnesses are constructed by the true
weak product rule, not supplied as derivative formula assumptions. -/
theorem nested_cutoff_scalar_identity {S T D : Set EuclideanPlane}
    (hT : IsOpen T) (hD : IsOpen D) (hDS : D ⊆ S) (hDT : D ⊆ T)
    {u v η f : EuclideanPlane → ℝ} (wu : DeGiorgi.MemW1pWitness 2 u S)
    (wv : DeGiorgi.MemW1pWitness 2 v T) (he : EqOn v u D)
    (hs : tsupport η ∩ T ⊆ D) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η) :
    ∃ wF : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2
        (fun x => cutoffFlux S (graphCoefficientField χ) u η x j) T,
      (fun x => cutoffForcing S (graphCoefficientField χ) wu.weakGrad f η x-
        ∑ j : Fin 2, (wF j).weakGrad x j) =ᵐ[volume.restrict T]
      cutoffScalarSource
        (fun j x => (graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) j)
        (fun x => η x*f x) v wv.weakGrad := by
  obtain ⟨hF,hg⟩ := nested_cutoff_forcing_eq_ae hT hD hDS hDT wu wv he hs χ
  have ha (j : Fin 2) := graph_cutoff_coefficient_C1_compact hχ hη hc j
  let wa (j : Fin 2) := compactC1MultiplyWitness hT wv (ha j).1 (ha j).2
  have heq (j : Fin 2) :
      (fun x => (graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) j*v x)
      =ᵐ[volume.restrict T] (fun x => cutoffFlux S (graphCoefficientField χ) u η x j) := by
    filter_upwards [hF j] with x hx
    rw [hx,mul_comm]
  let wF (j : Fin 2) := ProjectionWeak.witnessCongrAE (wa j) (heq j)
  refine ⟨wF,?_⟩
  filter_upwards [hg] with x hx
  rw [hx,graphCoefficientField_inner_symmetric,coefficientPlane_inner]
  simp only [Fin.sum_univ_two]
  change η x*f x-
    (wv.weakGrad x 0*(graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) 0+
     wv.weakGrad x 1*(graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) 1)-
    ((graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) 0*wv.weakGrad x 0+
      fderiv ℝ (fun y => (graphCoefficientField χ y (DeGiorgi.smoothGradField η y)) 0)
        x (EuclideanSpace.single 0 1)*v x+
     ((graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) 1*wv.weakGrad x 1+
      fderiv ℝ (fun y => (graphCoefficientField χ y (DeGiorgi.smoothGradField η y)) 1)
        x (EuclideanSpace.single 1 1)*v x)) = _
  dsimp [cutoffScalarSource]
  ring

end RadialPower.ProjectionBoundaryGeometry
