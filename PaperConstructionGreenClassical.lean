import PaperConstructionLiftingRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower.ProjectionWeak RadialPower.ProjectionSpatial
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open scoped Topology ContDiff NNReal
namespace PlanarArxiv.Construction
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual Perron regular part is the representative of every weak
logarithmic lifting, independently of the cutoff radius and Sobolev witness. -/
theorem greenRegularPart_ae_weak {Ω : Set E} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hgraph : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1) {ξ : E} (hξ : ξ∈Ω)
    (d : ℝ) (hd : 0<d) (hball : ball ξ d⊆Ω)
    {h : E→ℝ} (hh : IsWeakHarmonic Ω h)
    (ht : DeGiorgi.MemH01 (fun x=>h x-logBoundaryDatum ξ d hd x) Ω) :
    greenRegularPart ho hb hg ξ hξ =ᵐ[volume.restrict Ω] h := by
  obtain ⟨H,hH,hHa,hHb,hHH,_⟩ := classical_harmonic_replacement ho hb hg hgraph hα hα1
    (logBoundaryDatum_contDiff ξ hd 4) hh ht
  obtain ⟨hc,hharm,hboundary⟩ := greenRegularPart_spec ho hb hg ξ hξ
  have he : EqOn (greenRegularPart ho hb hg ξ hξ) H (closure Ω) :=
    harmonic_unique_on_closure ho hb hc hH.continuousOn hharm hHH
      (fun x hx=>(hboundary hx).trans
        ((hHb hx).trans (logBoundaryDatum_eq_on_boundary ho hd hball hx)).symm)
  exact ((he.mono subset_closure).aeEq_restrict ho.measurableSet).trans hHa

/-- The complete classical regular-part API needed by the original
projection formula, with C2,alpha geometry in place of C4 geometry. -/
theorem greenRegularPart_classical_spec {Ω : Set E} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hgraph : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1) (ξ : E) (hξ : ξ∈Ω) :
    let H := greenRegularPart ho hb hg ξ hξ
    ContDiffOn ℝ 2 H (closure Ω) ∧ HarmonicOnNhd H Ω ∧
      EqOn H (fun x=>Real.log (1/‖x-ξ‖)/(2*Real.pi)) (frontier Ω) ∧
      (∀ K : E→ℝ,ContinuousOn K (closure Ω) → HarmonicOnNhd K Ω →
        EqOn K (fun x=>Real.log (1/‖x-ξ‖)/(2*Real.pi)) (frontier Ω) →
        EqOn H K (closure Ω)) ∧
      ∀ (d : ℝ) (hd : 0<d),ball ξ d⊆Ω →
        ∀h : E→ℝ,IsWeakHarmonic Ω h →
          DeGiorgi.MemH01 (fun x=>h x-logBoundaryDatum ξ d hd x) Ω →
          H =ᵐ[volume.restrict Ω] h := by
  obtain ⟨hc,hh,hboundary⟩ := greenRegularPart_spec ho hb hg ξ hξ
  refine ⟨greenRegularPart_closed_C2 ho hb hg hgraph hα hα1 hξ,hh,hboundary,?_,?_⟩
  · intro K hK hKH hKb
    exact harmonic_unique_on_closure ho hb hc hK hh hKH
      (fun x hx=>(hboundary hx).trans (hKb hx).symm)
  · intro d hd hball h hH htrace
    exact greenRegularPart_ae_weak ho hb hg hgraph hα hα1 hξ d hd hball hH htrace

end PlanarArxiv.Construction
