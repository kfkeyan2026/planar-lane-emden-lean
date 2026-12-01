import PaperNonlinearBackgroundContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint
open scoped NNReal
open Set Filter Metric RadialShooting
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open Residual ProjectedLinear LinearInverse ProjectionCell Geometric Matching MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The same actual matching branch gives continuous backgrounds and literal
closed residuals at fixed p. No selected-root or remainder-family continuity
is supplied: uniqueness, actual shooting and actual Dirichlet equations
provide those ingredients. -/
theorem actual_same_branch_background_continuous {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg Cr m l u:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0 < k₀) (hk:k₀ ≤ k₁) (hH:0 ≤ H)
    {K:Set (Fin N → E)} (hK:IsCompact K) (hsub:K ⊆ admissibleConfigurations N Ω) :
    ∃P:ℝ,0 < P ∧ ∀p:ℝ,P ≤ p →
      ∀d:(Icc k₀ k₁ × K) → ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
      (∀t,(d t).p=p) → (∀t,(d t).κ=t.1) → (∀t,(d t).ξ=t.2) →
      (∀t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2‖ ≤ 1) →
      Continuous (fun t=>(d t).closedU) ∧ Continuous (fun t=>(d t).closedV) ∧
        Continuous (fun t=>(d t).closedResidual) := by
  obtain ⟨P₀,hP₀,hzcont⟩:=canonical_matching_family_joint_continuous hΩ hb hgraph hJ hk₀ hk hK hsub
  obtain ⟨P₁,_hP₁,hcells⟩:=hJ.uniform_matched_cells_continuous hk₀
  obtain ⟨P₂,_hP₂,hshift⟩:=hJ.uniform_shift hk₀ hk hH
  refine ⟨max P₀ (max P₁ P₂),hP₀.trans_le (le_max_left _ _),?_⟩
  intro p hp d hdp hdk hdx htube
  have hp₀:P₀ ≤ p:=(le_max_left _ _).trans hp
  have hp₁:P₁ ≤ p:=(le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hp₂:P₂ ≤ p:=(le_max_right _ _).trans ((le_max_right _ _).trans hp)
  have hmatch (t:Icc k₀ k₁ × K):matchingSystem p t.1 (canonicalRobin hΩ hb hgraph)
      (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2 (d t).z=0 := by
    simpa only [hdp t,hdk t,hdx t] using (d t).hmatch
  have hzc:Continuous (fun t=>(d t).z):=hzcont p hp₀ _ hmatch htube
  have hpc:Continuous (fun t=>(d t).p):=by
    simpa only [hdp] using (continuous_const:Continuous (fun _ : Icc k₀ k₁ × K=>p))
  have hκc:Continuous (fun t=>(d t).κ):=by
    simpa only [hdk,Function.comp_def] using (continuous_subtype_val.comp continuous_fst :
      Continuous (fun t:Icc k₀ k₁ × K=>(t.1:ℝ)))
  have hξc:Continuous (fun t=>(d t).ξ):=by
    simpa only [hdx,Function.comp_def] using (continuous_subtype_val.comp continuous_snd :
      Continuous (fun t:Icc k₀ k₁ × K=>(t.2:Fin N → E)))
  apply actual_background_closed_continuous hΩ hb hgraph d hpc hκc
  refine hcells (Icc k₀ k₁ × K) N (fun t=>(d t).p) (fun t=>(d t).κ)
    (fun t=>(d t).ξ) (fun t=>(d t).z) hpc hκc hξc hzc
    (fun t=>by simpa only [hdp t] using hp₁) (fun t=>(d t).hκ)
    ?_ (fun t=>(d t).hp) (fun t=>(d t).hq)
  intro t j
  exact hshift (d t).p (d t).κ ((d t).z j).2
    (by simpa only [hdp t] using hp₂) (d t).hκ ((d t).hz j).2

end PlanarArxiv.Construction
