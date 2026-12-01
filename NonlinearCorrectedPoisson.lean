import LinearActualLinearBackground
import NonlinearPhysicalScaling
import ResidualProjectionIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric RadialShooting
open scoped Topology BigOperators
namespace RadialPower.NonlinearFixedPoint
open ProjectedLinear ProjectionCell Residual Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge LinearInverse SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Finite addition preserves the full variational equation and genuine H01
trace; the correction is included without any regularity upgrade. -/
theorem isH01Poisson_finset_add {ι:Type*} {Ω:Set E} (hΩ:IsOpen Ω)
    (s:Finset ι) (F P:ι → E → ℝ) {f u:E → ℝ}
    (hP:∀i,IsH01Poisson Ω (F i) (P i)) (hu:IsH01Poisson Ω f u) :
    IsH01Poisson Ω (fun x=>(∑i∈s,F i x)+f x) (fun x=>(∑i∈s,P i x)+u x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,zero_add] using hu
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi,add_assoc] using isH01Poisson_add hΩ (hP i) ih

/-- The actual finite projected bubbles and the actual projected linear
solution solve the corrected positive-part system. The common multipliers
are unchanged. Neither corrected positivity nor C2 regularity is assumed. -/
theorem actual_corrected_projected_poisson {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg Cr m:ℝ} {K:Set (Fin N → E)}
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    {χ:ℝ → ℝ} (hχ:Continuous χ) {f g φ ψ:E → ℝ} {c:Fin N×Fin 2 → ℝ}
    (hs:d.Solution χ f g φ ψ c)
    (hf:∀x∈Ω,f x =
      -projectedResidualU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU d.RV x+
      physicalNonlinearRemainder d.p
        (∑j,matchedProjectionV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV j x) (ψ x))
    (hg:∀x∈Ω,g x =
      -projectedResidualV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU d.RV x+
      physicalNonlinearRemainder (d.κ*d.p)
        (∑j,matchedProjectionU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU j x) (φ x)) :
    let U:=fun x:E=>(∑j,matchedProjectionU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU j x)+φ x
    let V:=fun x:E=>(∑j,matchedProjectionV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV j x)+ψ x
    let Q:=fun x:E=>∑j,c j*d.testingWeight χ j x
    IsH01Poisson Ω (fun x=>(max (V x) 0)^d.p+Q x) U ∧
    IsH01Poisson Ω (fun x=>(max (U x) 0)^(d.κ*d.p)+Q x) V ∧
    ContDiffOn ℝ 1 U (closure Ω) ∧ ContDiffOn ℝ 1 V (closure Ω) ∧
    EqOn U (fun _=>0) (frontier Ω) ∧ EqOn V (fun _=>0) (frontier Ω) := by
  let PU:=matchedProjectionU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU
  let PV:=matchedProjectionV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV
  let U:=fun x:E=>(∑j,PU j x)+φ x
  let V:=fun x:E=>(∑j,PV j x)+ψ x
  let Q:=fun x:E=>∑j,c j*d.testingWeight χ j x
  have hnon:=actual_projected_sums_nonnegative hΩ hb hgraph d.p d.κ d.hp d.hq
    d.ξ d.z d.RU d.RV d.hspec
  have hres:=projected_residual_source_identity hΩ hb hgraph d.p d.κ d.hp d.hq
    d.ξ d.z d.RU d.RV (fun i=>⟨(d.hspec i).1,(d.hspec i).2.1,
      (d.hspec i).2.2.1,(d.hspec i).2.2.2.1⟩)
  have hPU:=isH01Poisson_finset_add hΩ Finset.univ
    (fun i x=>(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z i x) 0)^d.p)
    PU (fun i=>(d.hspec i).1) hs.hPu
  have hPV:=isH01Poisson_finset_add hΩ Finset.univ
    (fun i x=>(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z i x) 0)^(d.κ*d.p))
    PV (fun i=>(d.hspec i).2.1) hs.hPv
  have hU:IsH01Poisson Ω (fun x=>(max (V x) 0)^d.p+Q x) U := by
    apply isH01Poisson_source_congr hΩ hPU
    intro x hx
    dsimp only
    rw [hf x hx,(hres x hx).1]
    change (∑j,(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^d.p)+
      (d.p*(∑j,PV j x)^(d.p-1)*ψ x+
      (-((∑j,(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^d.p)-
        (∑j,PV j x)^d.p)+physicalNonlinearRemainder d.p (∑j,PV j x) (ψ x)+Q x)) = _
    unfold physicalNonlinearRemainder
    rw [max_eq_left (hnon x (subset_closure hx)).2.1]
    dsimp only [V]
    ring
  have hV:IsH01Poisson Ω (fun x=>(max (U x) 0)^(d.κ*d.p)+Q x) V := by
    apply isH01Poisson_source_congr hΩ hPV
    intro x hx
    dsimp only
    rw [hg x hx,(hres x hx).2.1]
    change (∑j,(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^(d.κ*d.p))+
      ((d.κ*d.p)*(∑j,PU j x)^(d.κ*d.p-1)*φ x+
      (-((∑j,(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^(d.κ*d.p))-
        (∑j,PU j x)^(d.κ*d.p))+physicalNonlinearRemainder (d.κ*d.p) (∑j,PU j x) (φ x)+Q x)) = _
    unfold physicalNonlinearRemainder
    rw [max_eq_left (hnon x (subset_closure hx)).1]
    dsimp only [U]
    ring
  have hUc:ContinuousOn U (closure Ω):=
    (continuousOn_finsetSum _ (fun j _=>(d.hspec j).2.2.1.continuousOn)).add hs.hu
  have hVc:ContinuousOn V (closure Ω):=
    (continuousOn_finsetSum _ (fun j _=>(d.hspec j).2.2.2.1.continuousOn)).add hs.hv
  have hQc:Continuous Q := continuous_finsetSum _ (fun j _=>
    (translationTestingWeight_continuous hχ
      (Real.exp (-(d.p*concentrationRate d.κ+(d.z j.1).1))) (d.ξ j.1) j.2).const_mul (c j))
  have hFU:ContinuousOn (fun x=>(max (V x) 0)^d.p+Q x) (closure Ω):=
    (((continuous_id.max continuous_const).comp_continuousOn hVc).rpow_const
      (fun _ _=>Or.inr (by linarith [d.hp]))).add hQc.continuousOn
  have hFV:ContinuousOn (fun x=>(max (U x) 0)^(d.κ*d.p)+Q x) (closure Ω):=
    (((continuous_id.max continuous_const).comp_continuousOn hUc).rpow_const
      (fun _ _=>Or.inr (by linarith [d.hq]))).add hQc.continuousOn
  obtain ⟨hU1,hUz⟩:=continuous_forcing_weak_solution_C1 hΩ hb hgraph hFU hU hUc
  obtain ⟨hV1,hVz⟩:=continuous_forcing_weak_solution_C1 hΩ hb hgraph hFV hV hVc
  exact ⟨hU,hV,hU1,hV1,hUz,hVz⟩

end RadialPower.NonlinearFixedPoint
