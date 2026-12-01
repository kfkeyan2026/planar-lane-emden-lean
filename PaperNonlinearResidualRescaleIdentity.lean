import PaperNonlinearNormalizedResidualW22

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric MeasureTheory InnerProductSpace RadialShooting
open scoped Topology ContDiff ENNReal BigOperators
namespace PlanarArxiv.Construction.ActualLinearBackground
open NonlinearFixedPoint Residual Residual.Spatial ProjectedLinear ProjectionCell ProjectionSpatial Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_rescaled_residual_identity {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ m ρ H Cg Cr:ℝ} {K:Set (Fin N→E)}
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) (i:Fin N) (y:E)
    (hy:d.ξ i+Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))•y∈Ω) :
    let L:=d.p*concentrationRate d.κ+(d.z i).1
    let δ:=Real.exp (-L)
    let A:=amplitudeU d.p (d.κ*d.p) L
    let B:=amplitudeV d.p (d.κ*d.p) L
    let eU:=(d.κ*d.p/A)*d.localBackgroundRemainderU i (d.ξ i+δ•y)
    let eV:=(d.p/B)*d.localBackgroundRemainderV i (d.ξ i+δ•y)
    let sol:=matchedProfile d.p d.κ (d.z i).2 d.hp d.hq
    δ^2*d.residualU (d.ξ i+δ•y)=
      δ^2*∑j∈Finset.univ.erase i,(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j (d.ξ i+δ•y)) 0)^d.p-
      (A/(d.κ*d.p))*(powerSource d.p (sol.v ‖y‖+eV)-powerSource d.p (sol.v ‖y‖)) ∧
    δ^2*d.residualV (d.ξ i+δ•y)=
      δ^2*∑j∈Finset.univ.erase i,(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j (d.ξ i+δ•y)) 0)^(d.κ*d.p)-
      (B/d.p)*(powerSource (d.κ*d.p) (sol.u ‖y‖+eU)-powerSource (d.κ*d.p) (sol.u ‖y‖)) := by
  intro L δ A B eU eV sol
  have hp:0<d.p := by linarith [d.hp]
  have hq:0<d.κ*d.p := by linarith [d.hq]
  have hk:0<d.κ := (mul_pos_iff_of_pos_right hp).mp hq
  have hA:0<A := Real.exp_pos _
  have hB:0<B := Real.exp_pos _
  have hu := normalized_physical_cell_identity sol.u (d.ξ i) (δ:=δ) (Real.exp_pos _) hA hq y
  have hv := normalized_physical_cell_identity sol.v (d.ξ i) (δ:=δ) (Real.exp_pos _) hB hp y
  change (d.κ*d.p/A)*matchedCellU d.p d.κ d.hp d.hq d.ξ d.z i (d.ξ i+δ•y)-d.κ*d.p=sol.u ‖y‖ at hu
  change (d.p/B)*matchedCellV d.p d.κ d.hp d.hq d.ξ d.z i (d.ξ i+δ•y)-d.p=sol.v ‖y‖ at hv
  have hu' : (A/(d.κ*d.p))*(d.κ*d.p+sol.u ‖y‖)=matchedCellU d.p d.κ d.hp d.hq d.ξ d.z i (d.ξ i+δ•y) := by
    rw [←hu]; field_simp [hk.ne']; ring
  have hv' : (B/d.p)*(d.p+sol.v ‖y‖)=matchedCellV d.p d.κ d.hp d.hq d.ξ d.z i (d.ξ i+δ•y) := by
    rw [←hv]; field_simp; ring
  have hh := actual_physical_source_increment_factors d.hp d.hq L (sol.v ‖y‖) (sol.u ‖y‖)
    (d.localBackgroundRemainderV i (d.ξ i+δ•y)) (d.localBackgroundRemainderU i (d.ξ i+δ•y))
  change δ^2*((max ((B/d.p)*(d.p+sol.v ‖y‖)+d.localBackgroundRemainderV i (d.ξ i+δ•y)) 0)^d.p-
    (max ((B/d.p)*(d.p+sol.v ‖y‖)) 0)^d.p)=_ ∧
    δ^2*((max ((A/(d.κ*d.p))*(d.κ*d.p+sol.u ‖y‖)+d.localBackgroundRemainderU i (d.ξ i+δ•y)) 0)^(d.κ*d.p)-
    (max ((A/(d.κ*d.p))*(d.κ*d.p+sol.u ‖y‖)) 0)^(d.κ*d.p))=_ at hh
  rw [hu',hv'] at hh
  have hsum := d.sum_eq_cell_add_localBackgroundRemainder i
  have hsumU := congrFun hsum.1 (d.ξ i+δ•y)
  have hsumV := congrFun hsum.2 (d.ξ i+δ•y)
  change d.sumU (d.ξ i+δ•y)=matchedCellU d.p d.κ d.hp d.hq d.ξ d.z i (d.ξ i+δ•y)+_ at hsumU
  change d.sumV (d.ξ i+δ•y)=matchedCellV d.p d.κ d.hp d.hq d.ξ d.z i (d.ξ i+δ•y)+_ at hsumV
  rw [←hsumU,←hsumV] at hh
  have hn:=actual_projected_sums_nonnegative hΩ hb hgraph d.p d.κ d.hp d.hq
    d.ξ d.z d.RU d.RV d.hspec (d.ξ i+δ•y) (subset_closure hy)
  change 0≤d.sumU (d.ξ i+δ•y) ∧ 0≤d.sumV (d.ξ i+δ•y) ∧ _ at hn
  rw [max_eq_left hn.1,max_eq_left hn.2.1] at hh
  have hru := finite_source_difference_split
    (fun j=>(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j (d.ξ i+δ•y)) 0)^d.p)
    ((d.sumV (d.ξ i+δ•y))^d.p) i
  have hrv := finite_source_difference_split
    (fun j=>(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j (d.ξ i+δ•y)) 0)^(d.κ*d.p))
    ((d.sumU (d.ξ i+δ•y))^(d.κ*d.p)) i
  constructor
  · change δ^2*((∑j,(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j (d.ξ i+δ•y)) 0)^d.p)-
      (d.sumV (d.ξ i+δ•y))^d.p)=_
    rw [hru]
    nlinarith only [hh.1]
  · change δ^2*((∑j,(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j (d.ξ i+δ•y)) 0)^(d.κ*d.p))-
      (d.sumU (d.ξ i+δ•y))^(d.κ*d.p))=_
    rw [hrv]
    nlinarith only [hh.2]

end PlanarArxiv.Construction.ActualLinearBackground


