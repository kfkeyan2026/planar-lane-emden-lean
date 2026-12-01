import ProjectionGraphCutoffFluxW12
import ProjectionFiniteBoundaryPoisson
import ProjectionGraphH2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- The real localized equation supplies genuine H2 after constructing the
missing W12 forcing components. The latter are not new input hypotheses. -/
theorem localized_graph_poisson_H2 {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    {η f P : EuclideanPlane → ℝ} (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hP : LocalizedGraphPoisson Ω HalfPlane χ η f P) :
    ∃ wv : DeGiorgi.MemW1pWitness 2
      (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x) HalfPlane,
      ∀ j : Fin 2, DeGiorgi.MemW1p 2 (fun x => wv.weakGrad x j) HalfPlane := by
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hS : IsOpen (euclideanGraphLift χ ⁻¹' Ω) :=
    hΩ.preimage (euclideanGraphLift_contDiff hχ₁).continuous
  have hT : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨hu,hv,wu,wv,_,_,hg,heq⟩ := hP
  let wF (j : Fin 2) :=
    (graph_cutoffFlux_components_memW12 hS hχ hu wu hη hηc j).someWitness.restrict hT (subset_univ _)
  refine ⟨wv,?_⟩
  exact compact_graph_forcing_H2 hχ hχc hv wv wF (hg.restrict HalfPlane)
    (fun φ hφ wφ => (heq φ hφ wφ).2.2.2)

/-- For every original solution, fixed geometry of a finite C4 chart gives
an actual H2 cutoff of its true graph pullback. This is a boundary Sobolev
conclusion derived from the original Poisson problem. -/
theorem finite_C4_uniform_localized_H2 {Ω V : Set EuclideanPlane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hV : IsOpen V)
    {ψ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hψ : ContDiffOn ℝ 4 ψ I)
    {c : ℝ} (hc : c ∈ I)
    (hbase : euclideanGraphLift ψ (coordinatesToPlane (c,0)) ∈ V)
    (hgraph : ∀ y ∈ V, y ∈ Ω ↔ ψ (y 0) < y 1) :
    ∃ s > 0, Metric.ball c s ⊆ I ∧ ∃ χ : ℝ → ℝ,
      ContDiff ℝ 4 χ ∧ HasCompactSupport χ ∧ EqOn χ ψ (Metric.ball c s) ∧
      χ c = ψ c ∧ ∃ R > 0,
      (∀ x ∈ Metric.ball (coordinatesToPlane (c,0)) R,
        x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ HalfPlane) ∧
      ∃ r > 0, r < R ∧ ∃ η : EuclideanPlane → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ Metric.ball (coordinatesToPlane (c,0)) R ∧
        EqOn η (fun _ => 1) (Metric.ball (coordinatesToPlane (c,0)) r) ∧
        ∀ f P : EuclideanPlane → ℝ, Continuous f → ProjectionWeak.IsH01Poisson Ω f P →
          LocalizedGraphPoisson Ω HalfPlane χ η f P ∧
          EqOn (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator
              (P ∘ euclideanGraphLift χ) x) (P ∘ euclideanGraphLift χ)
            (Metric.ball (coordinatesToPlane (c,0)) r ∩ HalfPlane) ∧
          ∃ wv : DeGiorgi.MemW1pWitness 2
            (fun x => η x*(euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x) HalfPlane,
            ∀ j : Fin 2, DeGiorgi.MemW1p 2 (fun x => wv.weakGrad x j) HalfPlane := by
  obtain ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r,hr,hrR,η,hη,hηc,hηs,hη1,hall⟩ :=
    finite_C4_uniform_localized_poisson hΩ hΩb hV hI hψ hc hbase hgraph
  refine ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r,hr,hrR,η,hη,hηc,hηs,hη1,?_⟩
  intro f P hf hP
  obtain ⟨hlocalP,hagree⟩ := hall f P hf hP
  exact ⟨hlocalP,hagree,localized_graph_poisson_H2 hΩ (hχ.of_le (by norm_num)) hχc
    (hη.of_le (by norm_cast)) hηc hlocalP⟩

#print axioms localized_graph_poisson_H2
#print axioms finite_C4_uniform_localized_H2
end RadialPower.ProjectionBoundaryGeometry
