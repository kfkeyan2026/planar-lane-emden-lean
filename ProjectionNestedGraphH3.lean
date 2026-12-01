import ProjectionNestedCutoffForcing
import ProjectionLocalizedGraphH2
import ProjectionGraphH3
import ProjectionSobolevSecondOrder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace BigOperators
namespace RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity
local notation "HalfPlane" => UpperHalfPlane

theorem localized_graph_poisson_H3_of_outer_H2 {Ω D : Set EuclideanPlane}
    (hD : IsOpen D) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (hDS : D ⊆ euclideanGraphLift χ ⁻¹' Ω) (hDT : D ⊆ HalfPlane)
    {η f P v : EuclideanPlane → ℝ} (hη : ContDiff ℝ 3 η) (hηc : HasCompactSupport η)
    (hs : tsupport η ∩ HalfPlane ⊆ D) (hf : ContDiff ℝ 1 f)
    (wv0 : DeGiorgi.MemW1pWitness 2 v HalfPlane)
    (hv0 : ∀ j : Fin 2, DeGiorgi.MemW1p 2 (fun x => wv0.weakGrad x j) HalfPlane)
    (he : EqOn v (P ∘ euclideanGraphLift χ) D)
    (hP : LocalizedGraphPoisson Ω HalfPlane χ η f P) :
    ∃ wv : DeGiorgi.MemW1pWitness 2
      (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x) HalfPlane,
      ∀ j : Fin 2, MemW2 (fun x => wv.weakGrad x j) HalfPlane := by
  have hT : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨_,hv,wu,wv,_,_,_,heq⟩ := hP
  obtain ⟨hF,hg⟩ := nested_cutoff_sources_memW2_W12 hT hD hDS hDT wu wv0 he hv0 hs
    hχ hη hηc (hf.comp (euclideanGraphLift_contDiff (hχ.of_le (by norm_num))))
  let wF (j : Fin 2) := (hF j).memW1p.someWitness
  have hFd (j : Fin 2) := (hF j).gradient_memW12 hT (wF j) j
  have hgnew : DeGiorgi.MemW1p 2
      (fun x => cutoffForcing (euclideanGraphLift χ ⁻¹' Ω) (graphCoefficientField χ)
        wu.weakGrad (f ∘ euclideanGraphLift χ) η x-∑ j, (wF j).weakGrad x j) HalfPlane := by
    convert! (hg.someWitness.add (((hFd 0).someWitness.add (hFd 1).someWitness).smul (-1))).memW1p using 1
    funext x
    simp only [Fin.sum_univ_two]
    ring
  have heqnew := (sobolev_forcing_scalar_reduction hT wv wF hg.someWitness.memLp
    (fun φ hφ wφ => (heq φ hφ wφ).2.2.2)).2
  obtain ⟨h2,h3⟩ := compact_graph_poisson_H3 hχ hχc hv wv hgnew.someWitness heqnew
  exact ⟨wv,fun j => ⟨(h2 j).someWitness,h3 j (h2 j).someWitness⟩⟩

end RadialPower.ProjectionBoundaryGeometry
