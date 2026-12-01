import PaperBoundedGreenOperator
import SharpH01ClosedHolder
import SharpPointwiseHolderCLM

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal ENNReal BoundedContinuousFunction
namespace PlanarArxiv.GreenOperator
open RadialPower RadialPower.SharpSchauder
open DifferentialGeometry.Analysis.Schauder
local notation "E" => PlanarPDE.Plane

/-- The actual bounded-source Green operator takes values in the full
closed-domain Holder Banach space. Zero extension and Morrey supply the
qualitative Holder property; the closed graph gives a domain constant. -/
theorem boundedGreenOperator_holder (D : PlanarPDE.Domain)
    (hg : ∀x∈frontier D.region,PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region x)
    {α : ℝ≥0} (hα : 0<α) (hα1 : α<1) :
    ∃T : Lp ℝ ∞ (volume.restrict D.region) →L[ℝ]
      BoundedHolderSpace (X:=closure D.region) (F:=ℝ) α,
      ∀f x,T f x=potential D hg f x := by
  let G := boundedGreenOperator D hg
  let L : Lp ℝ ∞ (volume.restrict D.region) →ₗ[ℝ] (closure D.region→ℝ) :=
    { toFun := fun f x=>G f x
      map_add' := by intro f g; ext x; simp
      map_smul' := by intro t f; ext x; simp }
  have hB (f : Lp ℝ ∞ (volume.restrict D.region)) : IsBoundedHolder α (L f) := by
    obtain ⟨K,hK⟩ := h01_closedC1_holder D.isOpen (D.compact.isBounded.subset subset_closure)
      (BoundaryGeometry.finite_C2_uniqueDiffOn_closure D.isOpen hg)
      (boundedGreenOperator_poisson D hg f).1 (boundedGreenOperator_closed_C1 D hg f) hα hα1
    have hh : HolderWith K α (L f) := by
      intro x y
      change edist (G f x) (G f y) ≤ K*edist x y^((α:ℝ))
      rw [boundedGreenOperator_apply,boundedGreenOperator_apply]
      exact hK x x.property y y.property
    apply ENNReal.add_ne_top.mpr
    constructor
    · apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      rw [eSupNormOn_le]
      intro x _
      exact ENNReal.ofReal_le_ofReal ((G f).norm_coe_le_norm x)
    · exact ne_top_of_le_ne_top ENNReal.coe_ne_top hh.eHolderNorm_le
  obtain ⟨T,hT⟩ := exists_boundedHolderCLM_of_pointwise L hB
    (fun x=>((BoundedContinuousFunction.evalCLM ℝ x).comp G).continuous)
  exact ⟨T,fun f x=>(hT f x).trans (boundedGreenOperator_apply D hg f x)⟩

end PlanarArxiv.GreenOperator
