import PaperC2HolderGreenInverse
import SharpActualHolderCoefficients
import ProjectionClassicalPointwisePoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower.ProjectionWeak RadialPower.ProjectedLinear RadialPower.SharpSchauder
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open scoped Topology ContDiff NNReal
namespace PlanarArxiv.Construction
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original all-H01 Poisson solution has an actual closed-C2
representative on a C2,alpha domain. The representative is the genuine Green
potential, and source agreement and weak uniqueness are proved explicitly. -/
theorem classical_Dirichlet_solution {Ω : Set E} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hgraph : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1) {f P : E→ℝ}
    (hf : ContDiff ℝ 1 f) (hP : IsH01Poisson Ω f P) :
    ∃v : E→ℝ,ContDiffOn ℝ 2 v (closure Ω) ∧
      v =ᵐ[volume.restrict Ω] P ∧ EqOn v (fun _=>0) (frontier Ω) ∧
      ∀x∈Ω,-Laplacian.laplacian v x=f x := by
  classical
  by_cases hne : Ω.Nonempty
  · let D : PlanarPDE.Domain := ⟨Ω,ho,hb.isCompact_closure,hne⟩
    obtain ⟨K,hK⟩ := contDiff_holderOn_compact hb.isCompact_closure hf hα1.le
    let fH := compactHolderRestriction hb.isCompact_closure hα hK
    let v := SchauderBridge.originalHolderGreen D hg hα fH
    have hregular := SchauderBridge.originalHolderGreen_regular D hg hα hα1 fH
    obtain ⟨A,hA,hjets⟩ := SchauderBridge.originalHolderGreen_qualitative D hg hgraph
      hα hα1 le_rfl fH
    have hsource : EqOn (closedDatumExtension (holderToBoundedContinuous hα fH)) f Ω := by
      intro x hx
      rw [closedDatumExtension_apply _ x (subset_closure hx),holderToBoundedContinuous_apply]
      rfl
    have hPv : IsH01Poisson Ω f v :=
      isH01Poisson_source_congr ho hregular.2.2.1 hsource
    have hae : v =ᵐ[volume.restrict Ω] P := hPv.ae_unique ho hb hP
    exact ⟨v,hjets.1,hae,hregular.2.1,
      fun x hx=>(poisson_pointwise_of_C2_representative ho hf.continuous.continuousOn
        hPv (hjets.1.mono subset_closure) Filter.EventuallyEq.rfl x hx).1⟩
  · have he : Ω=∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨fun _=>0,contDiffOn_const,?_,?_,?_⟩
    · simp [Filter.EventuallyEq,he]
    · simp only [he,frontier_empty,eqOn_empty]
    · simp only [he,mem_empty_iff_false,false_implies,implies_true]

end PlanarArxiv.Construction
