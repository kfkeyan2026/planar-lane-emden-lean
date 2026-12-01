import PaperNonlinearActualFamily
import PaperActualReducedFamilyData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ProjectedLinear RadialPower.NonlinearFixedPoint
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open Residual ProjectedLinear LinearInverse ProjectionCell Geometric Matching MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The same constructed nonlinear family packaged for spatial and reduced
equations. No reduced force, spatial estimate or continuity is assumed. -/
theorem actual_matching_reduced_background_family {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hcut:∀s,3*ρ ≤ s → χ s=0) :
    ∃H Cg P M Cc:ℝ,0 ≤ H ∧ 0 < Cg ∧ 0 < P ∧ 0 < M ∧ 0 < Cc ∧ ∀p:ℝ,P ≤ p →
      Nonempty (ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K) := by
  obtain ⟨H,Cg,P,M,Cc,hH,hCg,hP,hM,hCc,hFamily⟩ := actual_matching_nonlinear_family
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hK hsub hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hcut
  refine ⟨H,Cg,P,M,Cc,hH,hCg,hP,hM,hCc,?_⟩
  intro p hp
  obtain ⟨d,hdp,hdk,hdx,htube,S,z,c,_hSc,hzc,hcc,hpoint,hC1⟩ := hFamily p hp
  exact ⟨{
    d := d
    hdp := hdp
    hdk := hdk
    hdx := hdx
    htube := htube
    z := z
    c := c
    zContinuous := hzc
    cContinuous := hcc
    solution := fun t => (hpoint t).2.2.2.2.2.1
    small := fun t => (hpoint t).1
    multiplierSmall := fun t => (hpoint t).2.2.2.2.2.2.1
    zC1 := fun t => (hC1 t).1 t
    zC1continuous := fun t => (hC1 t).2 }⟩

end PlanarArxiv.Construction
