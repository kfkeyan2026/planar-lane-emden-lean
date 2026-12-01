import ProjectionNestedCutoffHigherForcing
import ProjectionGraphLocalizedEquation
import ProjectionGraphH4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace BigOperators
namespace RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

theorem localized_graph_poisson_H4_of_outer_H3 {Ω D : Set EuclideanPlane}
    (hD : IsOpen D) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 4 χ) (hχc : HasCompactSupport χ)
    (hDS : D ⊆ euclideanGraphLift χ ⁻¹' Ω) (hDT : D ⊆ HalfPlane)
    {η f P v : EuclideanPlane → ℝ} (hη : ContDiff ℝ 4 η) (hηc : HasCompactSupport η)
    (hs : tsupport η ∩ HalfPlane ⊆ D) (hf : ContDiff ℝ 2 f)
    (wv0 : DeGiorgi.MemW1pWitness 2 v HalfPlane)
    (hv0 : ∀ j : Fin 2, MemW2 (fun x => wv0.weakGrad x j) HalfPlane)
    (he : EqOn v (P ∘ euclideanGraphLift χ) D)
    (hP : LocalizedGraphPoisson Ω HalfPlane χ η f P) :
    ∃ wv : DeGiorgi.MemW1pWitness 2
      (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x) HalfPlane,
      (∀ j : Fin 2, MemW2 (fun x => wv.weakGrad x j) HalfPlane) ∧
      ∀ j : Fin 2, ∀ wj : DeGiorgi.MemW1pWitness 2 (fun x => wv.weakGrad x j) HalfPlane,
        ∀ k : Fin 2, MemW2 (fun x => wj.weakGrad x k) HalfPlane := by
  have hT : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨_,hv,wu,wv,_,_,_,heq⟩ := hP
  obtain ⟨hF,hg⟩ := nested_cutoff_sources_second_order hT hD hDS hDT wu wv0 he hv0 hs
    hχ hη hηc (hf.comp (euclideanGraphLift_contDiff (hχ.of_le (by norm_num))))
  choose wF hFd using hF
  have hgnew : MemW2
      (fun x => cutoffForcing (euclideanGraphLift χ ⁻¹' Ω) (graphCoefficientField χ)
        wu.weakGrad (f ∘ euclideanGraphLift χ) η x-∑ j, (wF j).weakGrad x j) HalfPlane := by
    simpa only [Fin.sum_univ_two] using hg.sub ((hFd 0 0).add (hFd 1 1))
  have heqnew := (sobolev_forcing_scalar_reduction hT wv wF hg.memW1p.someWitness.memLp
    (fun φ hφ wφ => (heq φ hφ wφ).2.2.2)).2
  exact ⟨wv,compact_graph_poisson_H4 hχ hχc hv wv hgnew heqnew⟩

end RadialPower.ProjectionBoundaryGeometry
