import PaperNonlinearClosedCorrectedPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint
open LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Exact variational equations and continuous sources of the SAME correction,
written as corrected power minus the sum of physical-cell sources plus Q. -/
theorem actual_correction_exterior_source_poisson {N:ℕ}{Ω:Set E}
    {hΩ:IsOpen Ω}{hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}{k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    {χ:ℝ→ℝ}(hχ:Continuous χ)
    (z:(closure Ω→ᵇℝ)×(closure Ω→ᵇℝ))(c:Fin N×Fin 2→ℝ)
    (hs:let F:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c) :
    let U:=fun x:E=>d.sumU x+closedDatumExtension z.1 x
    let V:=fun x:E=>d.sumV x+closedDatumExtension z.2 x
    let Q:=fun x:E=>∑j,c j*d.testingWeight χ j x
    let FU:=fun x:E=>(max (V x) 0)^d.p-
      (∑j,(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^d.p)+Q x
    let FV:=fun x:E=>(max (U x) 0)^(d.κ*d.p)-
      (∑j,(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^(d.κ*d.p))+Q x
    IsH01Poisson Ω FU (closedDatumExtension z.1) ∧
      IsH01Poisson Ω FV (closedDatumExtension z.2) ∧
      ContinuousOn FU (closure Ω) ∧ ContinuousOn FV (closure Ω) := by
  intro U V Q FU FV
  obtain ⟨hfu,hfv⟩:=actual_closed_nonlinear_forcing_identity d z
  have hnon:=actual_projected_sums_nonnegative hΩ hb hgraph d.p d.κ d.hp d.hq
    d.ξ d.z d.RU d.RV d.hspec
  have hPU:IsH01Poisson Ω FU (closedDatumExtension z.1):=by
    apply isH01Poisson_source_congr hΩ hs.hPu
    intro x hx
    dsimp only
    rw [hfu x hx,←d.residual_eq_original.1 hx]
    change d.p*(d.sumV x)^(d.p-1)*closedDatumExtension z.2 x+
      (-(d.residualU x)+physicalNonlinearRemainder d.p (d.sumV x) (closedDatumExtension z.2 x)+Q x)=FU x
    dsimp [FU,U,V,ActualLinearBackground.residualU,physicalNonlinearRemainder]
    rw [max_eq_left (show 0 ≤ d.sumV x from (hnon x (subset_closure hx)).2.1)]
    ring
  have hPV:IsH01Poisson Ω FV (closedDatumExtension z.2):=by
    apply isH01Poisson_source_congr hΩ hs.hPv
    intro x hx
    dsimp only
    rw [hfv x hx,←d.residual_eq_original.2 hx]
    change (d.κ*d.p)*(d.sumU x)^(d.κ*d.p-1)*closedDatumExtension z.1 x+
      (-(d.residualV x)+physicalNonlinearRemainder (d.κ*d.p) (d.sumU x) (closedDatumExtension z.1 x)+Q x)=FV x
    dsimp [FV,U,V,ActualLinearBackground.residualV,physicalNonlinearRemainder]
    rw [max_eq_left (show 0 ≤ d.sumU x from (hnon x (subset_closure hx)).1)]
    ring
  have hUc:ContinuousOn U (closure Ω):=d.sumU_continuous.add (closedDatumExtension z.1).continuous.continuousOn
  have hVc:ContinuousOn V (closure Ω):=d.sumV_continuous.add (closedDatumExtension z.2).continuous.continuousOn
  have hQc:Continuous Q:=continuous_finsetSum _ (fun j _=>
    (translationTestingWeight_continuous hχ _ _ _).const_mul (c j))
  have hC (p:ℝ)(hp:0<p)(f:E→ℝ)(hf:ContinuousOn f (closure Ω)):
      ContinuousOn (fun x=>(max (f x) 0)^p) (closure Ω):=
    ((continuous_id.max continuous_const).comp_continuousOn hf).rpow_const (fun _ _=>Or.inr hp.le)
  refine ⟨hPU,hPV,?_,?_⟩
  · exact ((hC d.p (by linarith [d.hp]) V hVc).sub
      (continuousOn_finsetSum _ (fun j _=>hC d.p (by linarith [d.hp]) _
        (matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z j).2.continuous.continuousOn))).add hQc.continuousOn
  · exact ((hC (d.κ*d.p) (by linarith [d.hq]) U hUc).sub
      (continuousOn_finsetSum _ (fun j _=>hC (d.κ*d.p) (by linarith [d.hq]) _
        (matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z j).1.continuous.continuousOn))).add hQc.continuousOn

end PlanarArxiv.Construction


