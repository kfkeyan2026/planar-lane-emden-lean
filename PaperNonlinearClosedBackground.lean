import NonlinearClosedBackground
import NonlinearClosedEstimates
import PaperNonlinearActualRemainder
import PaperResidualGlobalResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.LinearInverse
open scoped NNReal
open Set Metric
open scoped BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction.ActualLinearBackground
open NonlinearFixedPoint Residual ProjectedLinear ProjectionCell Geometric Matching MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}

theorem sumU_continuous (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) :
    ContinuousOn d.sumU (closure Ω) :=
  continuousOn_finsetSum _ (fun j _=>(d.hspec j).2.2.1.continuousOn)
theorem sumV_continuous (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) :
    ContinuousOn d.sumV (closure Ω) :=
  continuousOn_finsetSum _ (fun j _=>(d.hspec j).2.2.2.1.continuousOn)
def closedU (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) : closure Ω →ᵇ ℝ :=
  closedContinuousDatum hb d.sumU d.sumU_continuous
def closedV (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) : closure Ω →ᵇ ℝ :=
  closedContinuousDatum hb d.sumV d.sumV_continuous

/-- The source identity supplies a continuous representative of the literal
spatial-Laplacian residual. Equality is needed only on the original domain. -/
def residualU (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) : E→ℝ :=
  fun x=>(∑j,(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^d.p)-(d.sumV x)^d.p
def residualV (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) : E→ℝ :=
  fun x=>(∑j,(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^(d.κ*d.p))-(d.sumU x)^(d.κ*d.p)

theorem residualU_continuous (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) :
    ContinuousOn d.residualU (closure Ω) := by
  apply ContinuousOn.sub
  · apply continuousOn_finsetSum
    intro j _
    exact (((matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z j).2.continuous.max continuous_const).rpow_const
      (fun _=>Or.inr (by linarith [d.hp]))).continuousOn
  · exact d.sumV_continuous.rpow_const (fun _ _=>Or.inr (by linarith [d.hp]))
theorem residualV_continuous (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) :
    ContinuousOn d.residualV (closure Ω) := by
  apply ContinuousOn.sub
  · apply continuousOn_finsetSum
    intro j _
    exact (((matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z j).1.continuous.max continuous_const).rpow_const
      (fun _=>Or.inr (by linarith [d.hq]))).continuousOn
  · exact d.sumU_continuous.rpow_const (fun _ _=>Or.inr (by linarith [d.hq]))

theorem residual_eq_original (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) :
    EqOn d.residualU (projectedResidualU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU d.RV) Ω ∧
    EqOn d.residualV (projectedResidualV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU d.RV) Ω := by
  have hh:=projected_residual_source_identity hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU d.RV
    (fun j=>⟨(d.hspec j).1,(d.hspec j).2.1,(d.hspec j).2.2.1,(d.hspec j).2.2.2.1⟩)
  exact ⟨fun x hx=>(hh x hx).1.symm,fun x hx=>(hh x hx).2.1.symm⟩

def closedResidual (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) :
    (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ) :=
  (closedContinuousDatum hb d.residualU d.residualU_continuous,
    closedContinuousDatum hb d.residualV d.residualV_continuous)

theorem closedResidual_size (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (w:E→ℝ) : pairWeightedSize w d.closedResidual=
      starGauge Ω w (projectedResidualU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU d.RV)+
      starGauge Ω w (projectedResidualV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU d.RV) := by
  change closedWeightedSize w (closedContinuousDatum hb d.residualU d.residualU_continuous)+
    closedWeightedSize w (closedContinuousDatum hb d.residualV d.residualV_continuous)=_
  rw [closedWeightedSize_closedContinuousDatum,closedWeightedSize_closedContinuousDatum,
    starGauge_eq_of_eqOn d.residual_eq_original.1,starGauge_eq_of_eqOn d.residual_eq_original.2]

theorem nonlinear_closed_estimates (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    {w:E→ℝ} {C C₀:ℝ} (hn:NonlinearRemainderEstimates Ω w d.sumV d.sumU d.p (d.κ*d.p) C C₀) :
    NonlinearRemainderEstimates Ω w (closedDatumExtension d.closedV) (closedDatumExtension d.closedU) d.p (d.κ*d.p) C C₀ :=
  nonlinearRemainderEstimates_congr hn
    (fun x hx=>(closedDatumExtension_apply d.closedV x (subset_closure hx)).symm)
    (fun x hx=>(closedDatumExtension_apply d.closedU x (subset_closure hx)).symm)

end PlanarArxiv.Construction.ActualLinearBackground
