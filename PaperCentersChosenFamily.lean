import PaperReducedOriginalLimit
import PaperCentersActualRate
import ReducedCenterConfigurationNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction ContDiff
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The same actual family from the complete reduced-limit construction has
quantitative displacement control at every nearby force zero. This theorem
asserts no existence of such a zero and no Brouwer degree conclusion. -/
theorem original_reduced_centers_nondegenerate_rate {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N Ω)
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {ξstar:Fin N→E} (L:(Fin N→E) ≃L[ℝ] (Fin N→E))
    (hHess:HasFDerivAt (canonicalInteractionGradient hΩ hb hgraph)
      L.toContinuousLinearMap ξstar)
    (hcrit:canonicalInteractionGradient hΩ hb hgraph ξstar=0) :
    ∃ρ:ℝ,∃χ:ℝ→ℝ,∃H Cg P M Cc C Crate r c:ℝ,
      0 < ρ ∧ ContDiff ℝ ∞ χ ∧ ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      (∀s,χ s∈Icc (0:ℝ) 1) ∧ (∀s,|χ s| ≤ 1) ∧
      (∀s,0 ≤ s→s ≤ ρ→χ s=1) ∧ (∀s,2*ρ ≤ s→χ s=0) ∧
      (∀ᶠs in 𝓝 (0:ℝ),χ s=1) ∧
      (∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω) ∧
      (∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
      0 ≤ H ∧ 0 < Cg ∧ 0 < P ∧ 0 < M ∧ 0 < Cc ∧ 0 < C ∧ 0 < Crate ∧ 0 < r ∧ 0 < c ∧
      (∀ξ∈ball ξstar r,c*‖ξ-ξstar‖ ≤ ‖canonicalInteractionGradient hΩ hb hgraph ξ‖) ∧
      ∃A:(p:ℝ)→P ≤ p→ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,
      (∀p hp,Continuous (A p hp).force ∧ Continuous (A p hp).normalizedForce ∧
        (∀t:Icc k₀ k₁ × K,∀i:Fin N,
          ‖(A p hp).normalizedForce t i-canonicalInteractionGradient hΩ hb hgraph t.2 i‖ ≤ C*Real.log p/p ∧
          ((A p hp).force t i=0 ↔ ∀j:Fin 2,(A p hp).c t (i,j)=0)) ∧
        ∀t:Icc k₀ k₁ × K,
          canonicalOuterCoefficientU t.1*canonicalOuterCoefficientV t.1=(2*Real.pi*radialB t.1)^2*Real.exp 1 ∧
          0 < canonicalOuterCoefficientU t.1*canonicalOuterCoefficientV t.1) ∧
      (∀ε>0,∃Pε:ℝ,P ≤ Pε ∧ ∀p hp,Pε ≤ p→∀t:Icc k₀ k₁ × K,∀i:Fin N,
        ‖(A p hp).normalizedForce t i-canonicalInteractionGradient hΩ hb hgraph t.2 i‖<ε) ∧
      ∀p hp,∀t:Icc k₀ k₁ × K, (t.2:Fin N→E)∈ball ξstar r →
        (∀i,(A p hp).force t i=0) →
        ‖(t.2:Fin N→E)-ξstar‖ ≤ Crate*Real.log p/p ∧
        ‖WithLp.toLp 2 (t.2:Fin N→E)-WithLp.toLp 2 ξstar‖ ≤ Crate*Real.log p/p := by
  obtain ⟨ρ,χ,H,Cg,P₀,M,Cc,C,hρ,hχinf,hχ2,hχc,hχ01,hχb,hχone,hχcut,hχnear,
    hinside,hsep,hH,hCg,hP₀,hM,hCc,hC,A₀,hA₀,huniform⟩:=
    original_reduced_limit hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hK hsub hσ hσ2 hη hη1 hηm
  obtain ⟨r,B,c,hr,hB,hc,hlower,hrate⟩:=actual_reduced_center_zero_rate hΩ hb hgraph L hHess hcrit
  obtain ⟨Knorm,hKnorm,hNorm⟩:=configuration_euclidean_norm_bound N
  have hKpos:0<Knorm:=lt_of_lt_of_le zero_lt_one hKnorm
  let P:=max P₀ 1
  have hP:0 < P:=lt_of_lt_of_le hP₀ (le_max_left _ _)
  have hlarge {p:ℝ} (hp:P ≤ p):P₀ ≤ p:=(le_max_left _ _).trans hp
  have hone {p:ℝ} (hp:P ≤ p):1 ≤ p:=(le_max_right _ _).trans hp
  let A:(p:ℝ)→P ≤ p→ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K:=
    fun p hp=>A₀ p (hlarge hp)
  refine ⟨ρ,χ,H,Cg,P,M,Cc,C,Knorm*(B*C),r,c,hρ,hχinf,hχ2,hχc,hχ01,hχb,hχone,hχcut,hχnear,
    hinside,hsep,hH,hCg,hP,hM,hCc,hC,mul_pos hKpos (mul_pos hB hC),hr,hc,hlower,A,?_,?_,?_⟩
  · intro p hp
    exact hA₀ p (hlarge hp)
  · intro ε hε
    obtain ⟨Pε,hPε,he⟩:=huniform ε hε
    refine ⟨max P Pε,le_max_left _ _,?_⟩
    intro p hp hpε t i
    exact he p (hlarge hp) ((le_max_right _ _).trans hpε) t i
  · intro p hp t ht hz
    have hbound:=hrate k₀ k₁ ρ H Cg m η M Cc p C χ K hC.le (hone hp) (A p hp) t ht hz
      (fun i=>((hA₀ p (hlarge hp)).2.2.1 t i).1)
    have hnonneg:0 ≤ (B*C)*Real.log p/p:=(norm_nonneg _).trans hbound
    constructor
    · calc
        ‖(t.2:Fin N→E)-ξstar‖ ≤ (B*C)*Real.log p/p:=hbound
        _ ≤ Knorm*((B*C)*Real.log p/p):=le_mul_of_one_le_left hnonneg hKnorm
        _ = (Knorm*(B*C))*Real.log p/p:=by ring
    · calc
        ‖WithLp.toLp 2 (t.2:Fin N→E)-WithLp.toLp 2 ξstar‖ ≤ Knorm*‖(t.2:Fin N→E)-ξstar‖:=
          hNorm _ _
        _ ≤ Knorm*((B*C)*Real.log p/p):=mul_le_mul_of_nonneg_left hbound hKpos.le
        _ = (Knorm*(B*C))*Real.log p/p:=by ring

end PlanarArxiv.Construction
