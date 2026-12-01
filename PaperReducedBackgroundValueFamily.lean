import PaperReducedActualBackgroundGradientFamily
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import TransportRawSourceBCFC1
import PaperReducedCorrectionGradientFamily
import PaperTransportCorrectionActualSourcePoisson

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedC1
open scoped NNReal
namespace PlanarArxiv.Construction
open LinearInverse Matching Geometric Residual ProjectedLinear ProjectionWeak NonlinearFixedPoint
  ProjectionBoundaryRegularity.ClassicalBridge TransportCorrection
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original finite projection sum has genuine closed-value BCF C1
dependence through the actual C2 Dirichlet operator. The chosen harmonic
representatives need no assumed parameter regularity. -/
theorem actual_projected_background_contDiffOn {n:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) :
    ∃P:ℝ,1<P ∧ ∀p≥P,∀κ∈Icc k₀ k₁,∀hp:1<p,∀hq:1<κ*p,
    ∀U:Set (Fin n→E),IsOpen U→
    ∀z:(Fin n→E)→Fin n→ℝ×ℝ,ContDiffOn ℝ 1 z U→
    (∀ξ∈U,∀j,physicalMatchingS p κ z j ξ∈Icc l u)→
    ∀RU RV:(Fin n→E)→Fin n→E→ℝ,
    (∀ξ∈U,ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ (z ξ) (RU ξ) (RV ξ))→
    ∃BU BV:(Fin n→E)→closure Ω →ᵇ ℝ,
      ContDiffOn ℝ 1 BU U ∧ ContDiffOn ℝ 1 BV U ∧
      ∀ξ∈U,∀x:closure Ω,
        BU ξ x=∑j,matchedProjectionU hΩ hb hgraph p κ hp hq ξ (z ξ) (RU ξ) j x ∧
        BV ξ x=∑j,matchedProjectionV hΩ hb hgraph p κ hp hq ξ (z ξ) (RV ξ) j x := by
  classical
  obtain ⟨P,hP,hraw⟩ := actual_raw_sources_bcf_contDiffOn (n:=n) hb hJ hk₀
  refine ⟨P,hP,?_⟩
  intro p hpP κ hκ hp hq U hU z hz hs RU RV hspec
  obtain ⟨FU,FV,hFU,hFV,heFU,heFV⟩ := hraw p hpP κ hκ hp hq U hU z hz hs
  let PU (ξ:Fin n→E) (y:E) := ∑j,matchedProjectionU hΩ hb hgraph p κ hp hq ξ (z ξ) (RU ξ) j y
  let PV (ξ:Fin n→E) (y:E) := ∑j,matchedProjectionV hΩ hb hgraph p κ hp hq ξ (z ξ) (RV ξ) j y
  obtain ⟨G,_hGc,hG⟩ := exists_compact_dirichlet_operator_graph hΩ hb hgraph
  have hzero : IsH01Poisson Ω (fun _:E=>(0:ℝ)) (fun _:E=>(0:ℝ)) := by
    apply (hG 0 _ _ (fun _ _=>rfl) continuousOn_const).mp
    intro x
    rw [map_zero]
    rfl
  have hPU (ξ:Fin n→E) (hξ:ξ∈U) : IsH01Poisson Ω (closedDatumExtension (FU ξ)) (PU ξ) := by
    have hh := isH01Poisson_finset_add hΩ Finset.univ
      (fun j y=>(max (matchedCellV p κ hp hq ξ (z ξ) j y) 0)^p)
      (matchedProjectionU hΩ hb hgraph p κ hp hq ξ (z ξ) (RU ξ))
      (fun j=>(hspec ξ hξ j).1) hzero
    simp only [add_zero] at hh
    apply isH01Poisson_source_congr hΩ hh
    intro y hy
    rw [closedDatumExtension_apply _ y (subset_closure hy),heFU]
  have hPV (ξ:Fin n→E) (hξ:ξ∈U) : IsH01Poisson Ω (closedDatumExtension (FV ξ)) (PV ξ) := by
    have hh := isH01Poisson_finset_add hΩ Finset.univ
      (fun j y=>(max (matchedCellU p κ hp hq ξ (z ξ) j y) 0)^(κ*p))
      (matchedProjectionV hΩ hb hgraph p κ hp hq ξ (z ξ) (RV ξ))
      (fun j=>(hspec ξ hξ j).2.1) hzero
    simp only [add_zero] at hh
    apply isH01Poisson_source_congr hΩ hh
    intro y hy
    rw [closedDatumExtension_apply _ y (subset_closure hy),heFV]
  have hcU (ξ:Fin n→E) (hξ:ξ∈U) : ContinuousOn (PU ξ) (closure Ω) :=
    continuousOn_finsetSum _ (fun j _=>(hspec ξ hξ j).2.2.1.continuousOn)
  have hcV (ξ:Fin n→E) (hξ:ξ∈U) : ContinuousOn (PV ξ) (closure Ω) :=
    continuousOn_finsetSum _ (fun j _=>(hspec ξ hξ j).2.2.2.1.continuousOn)
  refine ⟨fun ξ=>G (FU ξ),fun ξ=>G (FV ξ),
    G.contDiff.comp_contDiffOn hFU,G.contDiff.comp_contDiffOn hFV,?_⟩
  intro ξ hξ x
  have hu := (hG (FU ξ) (closedDatumExtension (FU ξ)) (PU ξ)
    (fun y hy=>closedDatumExtension_apply _ y (subset_closure hy)) (hcU ξ hξ)).mpr (hPU ξ hξ)
  have hv := (hG (FV ξ) (closedDatumExtension (FV ξ)) (PV ξ)
    (fun y hy=>closedDatumExtension_apply _ y (subset_closure hy)) (hcV ξ hξ)).mpr (hPV ξ hξ)
  exact ⟨(hu x).symm,(hv x).symm⟩

end PlanarArxiv.Construction
