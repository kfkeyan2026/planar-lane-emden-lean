import LinearActualKernelRegularity
import LinearDirichletOperator
import ProjectionPoissonAETransfer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory
open scoped BoundedContinuousFunction
namespace RadialPower.ProjectedLinear
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual compact Dirichlet operator has precisely the genuine weak
solution graph, for any continuous representative and any equal forcing
on the open domain. This supplies the PDE from a Fredholm fixed point. -/
theorem exists_compact_dirichlet_operator_graph {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x) :
    ∃ T : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ), IsCompactOperator T ∧
      ∀ (f : closure Ω →ᵇ ℝ) (g u : E → ℝ),
        (∀x (hx : x∈Ω),g x=f ⟨x,subset_closure hx⟩) →
        ContinuousOn u (closure Ω) →
        ((∀x : closure Ω,u x=T f x) ↔ IsH01Poisson Ω g u) := by
  obtain ⟨T,hTc,C,hC,hmain⟩ := exists_compact_dirichlet_operator hΩ hb hgraph
  refine ⟨T,hTc,?_⟩
  intro f g u hg huc
  obtain ⟨P,hPc,hP,hPb,hPe,hbound,hunique⟩ := hmain f
  have hge : EqOn g (closedDatumExtension f) Ω := by
    intro x hx
    rw [closedDatumExtension_apply f x (subset_closure hx)]
    exact hg x hx
  constructor
  · intro he
    apply isH01Poisson_source_congr hΩ _ hge.symm
    apply hP.congr_ae
    filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
    exact (hPe ⟨x,subset_closure hx⟩).trans (he ⟨x,subset_closure hx⟩).symm
  · intro hu
    exact hunique g u hge hu huc

end RadialPower.ProjectedLinear

