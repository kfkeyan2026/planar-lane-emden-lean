import NonlinearOriginalSpatial
import PaperNonlinearFamilySpatialCore
import PaperNonlinearActualExteriorJets
import PaperActualReducedFamilySupply
import LinearOriginalRadialCutoff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open ReducedEquations LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Complete original spatial correction statement. The original cutoff and
one actual matching/nonlinear family are chosen before every target radius,
separation distance and Holder exponent. The identical family satisfies the
inner, annular and exterior estimates, including the physical boundary.
No parameter derivatives or target spatial estimates are assumed. -/
theorem lemma_4_7 {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N Ω)
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ) :
    ∃ρ:ℝ,∃χ:ℝ→ℝ,∃H Cg P M Cc:ℝ,
      0 < ρ ∧ ContDiff ℝ ∞ χ ∧ ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      (∀s,χ s∈Icc (0:ℝ) 1) ∧ (∀s,|χ s| ≤ 1) ∧
      (∀s,0 ≤ s→s ≤ ρ→χ s=1) ∧ (∀s,2*ρ ≤ s→χ s=0) ∧
      (∀ᶠs in 𝓝 (0:ℝ),χ s=1) ∧
      (∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω) ∧
      (∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
      0 ≤ H ∧ 0 < Cg ∧ 0 < P ∧ 0 < M ∧ 0 < Cc ∧
      ∃A:(p:ℝ)→P ≤ p→ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,
      ∀R:ℝ,0 < R→∀r:ℝ,0 < r→∀α:ℝ,0 < α→α < (α₀:ℝ)→
      ∃P' Ci Ca Ce:ℝ,P ≤ P' ∧ 0 < Ci ∧ 0 < Ca ∧ 0 < Ce ∧
        ∀p:ℝ,∀hp:P ≤ p,P' ≤ p→
        (∀t:Icc k₀ k₁ × K,∀i:Fin N,
          ActualInnerC2PairBound R α
            (Real.exp (-(((A p hp).d t).p*concentrationRate ((A p hp).d t).κ+
              (((A p hp).d t).z i).1)))
            (((A p hp).d t).ξ i)
            (closedDatumExtension ((A p hp).z t).1)
            (closedDatumExtension ((A p hp).z t).2)
            (Ci*(Real.exp (-(p*concentrationRate t.1)))^η)) ∧
        (∀t:Icc k₀ k₁ × K,∀i:Fin N,∀x:E,
          0 < ‖x-((A p hp).d t).ξ i‖→‖x-((A p hp).d t).ξ i‖ ≤ ρ→
          ‖x-((A p hp).d t).ξ i‖*
            (‖fderiv ℝ (closedDatumExtension ((A p hp).z t).1:E→ℝ) x‖+
             ‖fderiv ℝ (closedDatumExtension ((A p hp).z t).2:E→ℝ) x‖) ≤
              Ca*(Real.exp (-(p*concentrationRate t.1)))^η) ∧
        ∀t:Icc k₀ k₁ × K,
          ActualExteriorC2Bound Ω ((A p hp).d t).ξ r α
            (closedDatumExtension ((A p hp).z t).1)
            (closedDatumExtension ((A p hp).z t).2)
            (Ce*(Real.exp (-(p*concentrationRate t.1)))^η) := by
  classical
  obtain ⟨ρ,hρ,hinside,hsep,χ,hχinf,hχ2,hχc,hχ01,hχb,hone,hnear,hcut2,hcut3⟩:=
    compact_configuration_original_cutoff hΩ hK hsub
  obtain ⟨H,Cg,P,M,Cc,hH,hCg,hP,hM,hCc,hFamily⟩:=actual_matching_reduced_background_family
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hK hsub hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ2 hnear hcut3
  let A:(p:ℝ)→P ≤ p→ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K:=
    fun p hp=>Classical.choice (hFamily p hp)
  refine ⟨ρ,χ,H,Cg,P,M,Cc,hρ,hχinf,hχ2,hχc,hχ01,hχb,hone,hcut2,hnear,
    hinside,hsep,hH,hCg,hP,hM,hCc,A,?_⟩
  intro R hR r hr α hα hαdomain
  have hα1 : α<1 := hαdomain.trans (show (α₀:ℝ)<1 from hα₀1)
  obtain ⟨Pc,Ci,Ca,hPc,hCi,hCa,hCore⟩:=actual_family_inner_annular_uniform
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg.le hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ2 hnear hone hcut3 hM hCc.le hR hα hα1
  obtain ⟨Pe,Ce,hPe,hCe,hExt⟩:=actual_nonlinear_exterior_spatial_jets
    (Cr:=Cg) hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg.le hCg.le hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ2 hnear hM hCc.le hr hα hα1 hαdomain.le
  refine ⟨P+Pc+Pe,Ci,Ca,Ce,by linarith,hCi,hCa,hCe,?_⟩
  intro p hp hp'
  have hc:=hCore p (by linarith) (A p hp)
  refine ⟨hc.1,hc.2,?_⟩
  intro t
  have he:=hExt ((A p hp).d t) (by rw [(A p hp).hdp]; linarith)
    ((A p hp).z t) ((A p hp).c t) ((A p hp).solution t)
    ((A p hp).small t) ((A p hp).multiplierSmall t)
  simpa only [(A p hp).hdp,(A p hp).hdk] using he

end PlanarArxiv.Construction
