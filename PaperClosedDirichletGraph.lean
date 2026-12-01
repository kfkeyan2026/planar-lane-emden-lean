import PaperClosedGreenOperator
import LinearClosedDirichletGraphBridge
import SignedGreenPoissonAddition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace PlanarArxiv.GreenOperator
open PlanarPDE.NormalizedBoundary
open RadialPower.ProjectedLinear RadialPower.ProjectionWeak RadialPower.SignedGreen
local notation "E" => PlanarPDE.Plane
variable (D : PlanarPDE.Domain)
variable (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)

/-- The compact map constructed from the literal original Green kernel has
exactly the genuine Dirichlet graph, including arbitrary equal sources in the
open domain and arbitrary continuous closed-domain weak representatives. -/
theorem closedGreenOperator_graph : ClosedDirichletGraph (closedGreenOperator D hg) := by
  intro f g u hge huc
  have hs : EqOn g (closedDatumExtension f) D.region := by
    intro x hx
    rw [closedDatumExtension_apply f x (subset_closure hx)]
    exact hge x hx
  have hP := closedGreenOperator_poisson D hg f
  have hPc := (closedGreenOperator_continuous_zero D hg f).1
  constructor
  · intro he
    apply isH01Poisson_source_congr D.isOpen _ hs.symm
    apply hP.congr_ae
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact (closedGreenOperator_apply D hg f ⟨x,subset_closure hx⟩).symm.trans
      (he ⟨x,subset_closure hx⟩).symm
  · intro hu x
    have hsame := continuous_dirichlet_representatives_unique D.isOpen
      (D.compact.isBounded.subset subset_closure)
      (isH01Poisson_source_congr D.isOpen hu hs) hP huc hPc.continuousOn
    exact (hsame x.property).trans (closedGreenOperator_apply D hg f x).symm

include hg in
/-- Original C2 replacement for the old C4 compact Dirichlet graph entrance. -/
theorem exists_original_compact_dirichlet_operator_graph :
    ∃ G : (closure D.region →ᵇ ℝ) →L[ℝ] (closure D.region →ᵇ ℝ),
      IsCompactOperator G ∧ ClosedDirichletGraph G :=
  ⟨closedGreenOperator D hg,closedGreenOperator_compact D hg,closedGreenOperator_graph D hg⟩

end PlanarArxiv.GreenOperator

namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary
open RadialPower.ProjectedLinear RadialPower.ProjectionWeak
local notation "E" => PlanarPDE.Plane

/-- The domain-set version includes the empty case and can replace the old
C4 entrance without changing the downstream Fredholm solution types. -/
theorem exists_compact_dirichlet_operator_graph {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x) :
    ∃ G : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ),
      IsCompactOperator G ∧ ClosedDirichletGraph G := by
  classical
  by_cases hne : Ω.Nonempty
  · let D : PlanarPDE.Domain := ⟨Ω,hΩ,hb.isCompact_closure,hne⟩
    exact GreenOperator.exists_original_compact_dirichlet_operator_graph D hg
  · have he : Ω=∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨0,isCompactOperator_zero,?_⟩
    intro f g u _ _
    have hgu : IsH01Poisson Ω g u := by
      obtain ⟨v,hv,_⟩ := RadialPower.SignedGreen.l2_poisson_exists_unique hΩ hb
        (show MemLp g 2 (volume.restrict Ω) by simp [he])
      exact hv.congr_ae (by simp [Filter.EventuallyEq,he])
    exact iff_of_true (fun x => by simpa [he] using x.property) hgu

end PlanarArxiv.Construction
