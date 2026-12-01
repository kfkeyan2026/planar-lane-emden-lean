import PaperIdentificationGreenAffine
import PaperIdentificationGreenSourceAlgebra

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

/-- Quantitative signed Green comparison for one physical core and its
entire finite radial source. The rescaling identity is literal, and the
potential difference consists of genuine integrals. -/
theorem physical_core_projection_error_bound (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) :
    ∃K>0,∀(f g e:Plane→ℝ),ContinuousOn f (closure D.region)→
      ContinuousOn g (closure D.region)→∀S:Set Plane,MeasurableSet S→
      ∀γ δ C t:ℝ,0<δ→0≤C→0≤t→LogSourceErrorBound γ δ C e→∀ξ:Plane,
      ((fun z=>S.indicator f z-g z)=fun z=>t*(δ^2)⁻¹*e (δ⁻¹ • (z-ξ)))→∀x:Plane,
      |GreenOperator.potential D hg (S.indicator f) x-GreenOperator.potential D hg g x|≤
        K*t*C*(1+|Real.log δ|)*δ^γ := by
  obtain ⟨K,hK,hb⟩:=green_log_source_error_bound D hg
  refine ⟨K,hK,?_⟩
  intro f g e hf hgc S hS γ δ C t hδ hC ht he ξ hid x
  rw [←potential_indicator_continuous_sub D hg hf hgc hS x,hid]
  have hassoc:(fun z=>t*(δ^2)⁻¹*e (δ⁻¹ • (z-ξ)))=
      (fun z=>t*((δ^2)⁻¹*e (δ⁻¹ • (z-ξ)))):=by funext z; ring
  rw [hassoc,GreenOperator.potential_const_mul,abs_mul,abs_of_nonneg ht]
  have hh:=mul_le_mul_of_nonneg_left (hb γ δ C hδ hC e he ξ x) ht
  exact hh.trans_eq (by ring)

end PlanarArxiv.Multicore
