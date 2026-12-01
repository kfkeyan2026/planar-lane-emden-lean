import ProjectionNestedCutoffForcing
import ProjectionCompactThirdOrder
import ProjectionGraphCutoffCoefficientThird

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity

theorem nested_cutoff_sources_second_order {S T D : Set EuclideanPlane}
    (hT : IsOpen T) (hD : IsOpen D) (hDS : D ⊆ S) (hDT : D ⊆ T)
    {u v η f : EuclideanPlane → ℝ} (wu : DeGiorgi.MemW1pWitness 2 u S)
    (wv : DeGiorgi.MemW1pWitness 2 v T) (he : EqOn v u D)
    (hH3 : ∀ j : Fin 2, MemW2 (fun x => wv.weakGrad x j) T)
    (hs : tsupport η ∩ T ⊆ D) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 4 χ)
    (hη : ContDiff ℝ 4 η) (hc : HasCompactSupport η) (hf : ContDiff ℝ 2 f) :
    (∀ j : Fin 2, ∃ wF : DeGiorgi.MemW1pWitness 2
      (fun x => cutoffFlux S (graphCoefficientField χ) u η x j) T,
        ∀ k : Fin 2, MemW2 (fun x => wF.weakGrad x k) T) ∧
    MemW2 (cutoffForcing S (graphCoefficientField χ) wu.weakGrad f η) T := by
  obtain ⟨hF,hg⟩ := nested_cutoff_forcing_eq_ae hT hD hDS hDT wu wv he hs χ
  constructor
  · intro j
    obtain ⟨ha,hac⟩ := graph_cutoff_coefficient_C3_compact hχ hη hc j
    let wa := compactC1MultiplyWitness hT wv (ha.of_le (by norm_num)) hac
    have heq : (fun x => (graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) j*v x)
        =ᵐ[volume.restrict T] (fun x => cutoffFlux S (graphCoefficientField χ) u η x j) := by
      filter_upwards [hF j] with x hx
      rw [hx,mul_comm]
    let wF := ProjectionWeak.witnessCongrAE wa heq
    exact ⟨wF,compactC3MultiplyWitness_gradient_memW2 hT wv hH3 ha hac⟩
  · have hηf := compactC2_memW2 hT ((hη.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).mul hf) hc.mul_right
    have hpair := graph_cutoff_gradient_pairing_memW2 hT (hχ.of_le (by norm_num))
      (hη.of_le (by norm_num)) hc hH3
    exact (hηf.sub hpair).congr_ae hg.symm

end RadialPower.ProjectionBoundaryGeometry
