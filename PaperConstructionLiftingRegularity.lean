import PaperConstructionHarmonicReplacement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric InnerProductSpace
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower.ProjectionWeak RadialPower.ProjectionSpatial
open scoped Topology ContDiff NNReal
namespace PlanarArxiv.Construction
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem harmonicLift_closed_C2 {Ω : Set E} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hgraph : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1) (f : RadialPower.MatchingGreen.liftingData) :
    ContDiffOn ℝ 2 (harmonicLift ho hb hg f) (closure Ω) := by
  have hf : ContDiff ℝ 4 (f : E→ℝ) := f.property
  obtain ⟨h,hh,ht,_⟩ := weak_harmonic_replacement_of_contDiff_one ho hb
    (hf.of_le (by norm_num))
  obtain ⟨H,hH,_,hboundary,hHH,_⟩ := classical_harmonic_replacement ho hb hg hgraph hα hα1 hf hh ht
  have he := harmonicLift_unique ho hb hg hf.continuous.continuousOn hH.continuousOn hHH hboundary
  exact hH.congr he

/-- Same specification as the R56 lifting API, with the original
C2,alpha boundary hypotheses proved sufficient for closed C2 regularity. -/
theorem lifting_closed_spec {Ω : Set E} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hgraph : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1) (f : RadialPower.MatchingGreen.liftingData) :
    ContDiffOn ℝ 2 (harmonicLift ho hb hg f) (closure Ω) ∧
      HarmonicOnNhd (harmonicLift ho hb hg f) Ω ∧
      EqOn (harmonicLift ho hb hg f) f (frontier Ω) :=
  ⟨harmonicLift_closed_C2 ho hb hg hgraph hα hα1 f,
    (harmonicLift_spec ho hb hg (show ContDiff ℝ 4 (f : E→ℝ) from f.property).continuous.continuousOn).2⟩

theorem greenRegularPart_closed_C2 {Ω : Set E} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hgraph : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1) {ξ : E} (hξ : ξ∈Ω) :
    ContDiffOn ℝ 2 (greenRegularPart ho hb hg ξ hξ) (closure Ω) := by
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp ho ξ hξ
  let f : RadialPower.MatchingGreen.liftingData :=
    ⟨logBoundaryDatum ξ d hd,logBoundaryDatum_contDiff ξ hd 4⟩
  have he := lifting_eq_greenRegularPart ho hb hg f hξ
    (logBoundaryDatum_eq_on_boundary ho hd hball)
  exact (harmonicLift_closed_C2 ho hb hg hgraph hα hα1 f).congr he.symm

end PlanarArxiv.Construction
