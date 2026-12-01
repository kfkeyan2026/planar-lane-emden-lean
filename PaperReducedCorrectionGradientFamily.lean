import PaperReducedCorrectionGradientOperator
import PaperClosedDirichletGraph

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry
open RadialPower RadialPower.ReducedC1
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
namespace PlanarArxiv.Construction
open ProjectedLinear ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- C1 closed-source dependence gives C1 dependence of the entire true
closed spatial-gradient field, for the same weak solution representatives. -/
theorem actual_poisson_gradient_family_contDiffOn {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {U : Set X} (F : X → closure Ω →ᵇ ℝ) (u : X → E → ℝ)
    (hF : ContDiffOn ℝ 1 F U)
    (hP : ∀t∈U,IsH01Poisson Ω (closedDatumExtension (F t)) (u t))
    (hu : ∀t∈U,ContinuousOn (u t) (closure Ω)) :
    ∃V : X → closure Ω →ᵇ (E →L[ℝ] ℝ),ContDiffOn ℝ 1 V U ∧
      ∀t∈U,∀x:closure Ω,V t x=fderivWithin ℝ (u t) (closure Ω) x := by
  obtain ⟨G,_hGc,hG⟩ := exists_compact_dirichlet_operator_graph hΩ hb hgraph
  have hPo (f : closure Ω →ᵇ ℝ) :
      IsH01Poisson Ω (closedDatumExtension f) (closedDatumExtension (G f)) := by
    apply (hG f _ _ (fun x hx => closedDatumExtension_apply f x (subset_closure hx))
      (closedDatumExtension (G f)).continuous.continuousOn).mp
    intro x
    exact closedDatumExtension_apply (G f) x x.property
  obtain ⟨J,hJ⟩ := exists_closed_dirichlet_gradient_operator hΩ hb hgraph G hPo
  have hJc : ContDiff ℝ 1 (fun f : closure Ω →ᵇ ℝ => J f) := by
    exact ContinuousLinearMap.contDiff (𝕜 := ℝ) («E» := closure Ω →ᵇ ℝ)
      (F := closure Ω →ᵇ (E →L[ℝ] ℝ)) J
  refine ⟨fun t => J (F t),hJc.comp_contDiffOn hF,?_⟩
  intro t ht x
  rw [hJ]
  have he : EqOn (u t) (closedDatumExtension (G (F t))) (closure Ω) := by
    have hh := (hG (F t) _ _ (fun y hy => closedDatumExtension_apply (F t) y (subset_closure hy))
      (hu t ht)).mpr (hP t ht)
    intro y hy
    exact (hh ⟨y,hy⟩).trans (closedDatumExtension_apply (G (F t)) y hy).symm
  exact (fderivWithin_congr' he x.property).symm

end PlanarArxiv.Construction
