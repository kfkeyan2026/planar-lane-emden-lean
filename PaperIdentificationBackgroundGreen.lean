import PaperIdentificationProjectionContraction
import PaperActualProjectedPotentialC1
import ResidualProjectionSumPDE
import ResidualProjectionPositiveActual

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
open RadialPower RadialPower.Geometric RadialPower.ProjectedLinear RadialPower.ProjectionWeak
open RadialPower.Residual
local notation "Plane" => PlanarPDE.Plane

theorem background_projection_green_identity (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {N:ℕ} {k₀ k₁ ρ H Cg Cr m:ℝ} {K:Set (Fin N→Plane)}
    (d:ActualLinearBackground D.isOpen (D.compact.isBounded.subset subset_closure) hg k₀ k₁ ρ H Cg Cr m K)
    (i:Fin N) :
    EqOn (matchedProjectionU D.isOpen (D.compact.isBounded.subset subset_closure) hg
      d.p d.κ d.hp d.hq d.ξ d.z d.RU i)
      (GreenOperator.potential D hg (fun x=>(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z i x) 0)^d.p))
      (closure D.region) ∧
    EqOn (matchedProjectionV D.isOpen (D.compact.isBounded.subset subset_closure) hg
      d.p d.κ d.hp d.hq d.ξ d.z d.RV i)
      (GreenOperator.potential D hg (fun x=>(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z i x) 0)^(d.κ*d.p)))
      (closure D.region) := by
  obtain ⟨hU,hV⟩:=matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z i
  have hfU:Continuous (fun x=>(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z i x) 0)^d.p):=
    (hV.continuous.max continuous_const).rpow_const (fun _=>Or.inr (zero_lt_one.trans d.hp).le)
  have hfV:Continuous (fun x=>(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z i x) 0)^(d.κ*d.p)):=
    (hU.continuous.max continuous_const).rpow_const (fun _=>Or.inr (zero_lt_one.trans d.hq).le)
  obtain ⟨hu,hv,hu2,hv2,huz,hvz⟩:=d.hspec i
  constructor
  · apply GreenOperator.classical_green_identity D hg hfU.continuousOn hu2.continuousOn huz
      (fun x hx=>((hu2.mono subset_closure) x hx).contDiffAt (D.isOpen.mem_nhds hx))
    intro x hx
    exact (ProjectionBoundaryRegularity.ClassicalBridge.poisson_pointwise_of_C2_representative
      D.isOpen hfU.continuousOn hu (hu2.mono subset_closure) EventuallyEq.rfl x hx).1
  · apply GreenOperator.classical_green_identity D hg hfV.continuousOn hv2.continuousOn hvz
      (fun x hx=>((hv2.mono subset_closure) x hx).contDiffAt (D.isOpen.mem_nhds hx))
    intro x hx
    exact (ProjectionBoundaryRegularity.ClassicalBridge.poisson_pointwise_of_C2_representative
      D.isOpen hfV.continuousOn hv (hv2.mono subset_closure) EventuallyEq.rfl x hx).1

end PlanarArxiv.Multicore
