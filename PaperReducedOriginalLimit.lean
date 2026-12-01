import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import PaperReducedActualMatchingFamily
import PaperReducedActualFamilyForceContinuity
import LinearOriginalRadialCutoff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction ContDiff
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The complete original reduced-limit statement on an actually chosen
matching and nonlinear correction branch. The radius, original radial
cutoff and all constants precede p. One family is selected for every large
p; its literal force is continuous, has the stated normalized interaction
gradient and uniform logarithmic rate, and hence converges uniformly.
No derivative with respect to a center is assumed or taken. -/
theorem original_reduced_limit {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀ x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N Ω)
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ) :
    ∃ρ:ℝ,∃χ:ℝ→ℝ,∃H Cg P M Cc C:ℝ,
      0 < ρ ∧ ContDiff ℝ ∞ χ ∧ ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      (∀s,χ s∈Icc (0:ℝ) 1) ∧ (∀s,|χ s| ≤ 1) ∧
      (∀s,0 ≤ s→s ≤ ρ→χ s=1) ∧ (∀s,2*ρ ≤ s→χ s=0) ∧
      (∀ᶠs in 𝓝 (0:ℝ),χ s=1) ∧
      (∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω) ∧
      (∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
      0 ≤ H ∧ 0 < Cg ∧ 0 < P ∧ 0 < M ∧ 0 < Cc ∧ 0 < C ∧
      ∃A:(p:ℝ)→P ≤ p→ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,
      (∀p hp,Continuous (A p hp).force ∧ Continuous (A p hp).normalizedForce ∧
        (∀t:Icc k₀ k₁ × K,∀i:Fin N,
          ‖(A p hp).normalizedForce t i-canonicalInteractionGradient hΩ hb hgraph t.2 i‖ ≤ C*Real.log p/p ∧
          ((A p hp).force t i=0 ↔ ∀j:Fin 2,(A p hp).c t (i,j)=0)) ∧
        ∀t:Icc k₀ k₁ × K,
          canonicalOuterCoefficientU t.1*canonicalOuterCoefficientV t.1=(2*Real.pi*radialB t.1)^2*Real.exp 1 ∧
          0 < canonicalOuterCoefficientU t.1*canonicalOuterCoefficientV t.1) ∧
      ∀ε>0,∃Pε:ℝ,P ≤ Pε ∧ ∀p hp,Pε ≤ p→∀t:Icc k₀ k₁ × K,∀i:Fin N,
        ‖(A p hp).normalizedForce t i-canonicalInteractionGradient hΩ hb hgraph t.2 i‖<ε := by
  classical
  obtain ⟨ρ,hρ,hinside,hsep,χ,hχinf,hχ2,hχc,hχ01,hχb,hχone,hnear,hcut2,_hcut3⟩:=
    compact_configuration_original_cutoff hΩ hK hsub
  obtain ⟨H,Cg,P₀,M,Cc,C,hH,hCg,hP₀,hM,hCc,hC,hFamily⟩:=actual_matching_reduced_family
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hK hsub hinside hsep hσ hσ2 hη hη1 hηm hχb hχ2 hnear hχ01 hcut2
  obtain ⟨P₁,hP₁,hContinuous⟩:=actual_reduced_family_force_continuous
    (Cg:=Cg) (η:=η) (M:=M) (Cc:=Cc)
    hΩ hb hgraph hJ hk₀ hk hρ hH hK hsub hinside hχ2.continuous
  let P:=P₀+P₁
  have hlarge {p:ℝ} (hp:P ≤ p):P₀ ≤ p:=by dsimp [P] at hp; linarith
  have hlarge' {p:ℝ} (hp:P ≤ p):P₁ ≤ p:=by dsimp [P] at hp; linarith
  let A:(p:ℝ)→P ≤ p→ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K:=
    fun p hp=>Classical.choose (hFamily p (hlarge hp))
  have hA (p:ℝ) (hp:P ≤ p):
      (∀t:Icc k₀ k₁ × K,∀i:Fin N,
        ‖(A p hp).normalizedForce t i-canonicalInteractionGradient hΩ hb hgraph t.2 i‖ ≤ C*Real.log p/p ∧
        ((A p hp).force t i=0 ↔ ∀j:Fin 2,(A p hp).c t (i,j)=0)) ∧
      ∀t:Icc k₀ k₁ × K,
        canonicalOuterCoefficientU t.1*canonicalOuterCoefficientV t.1=(2*Real.pi*radialB t.1)^2*Real.exp 1 ∧
        0 < canonicalOuterCoefficientU t.1*canonicalOuterCoefficientV t.1:=
    Classical.choose_spec (hFamily p (hlarge hp))
  refine ⟨ρ,χ,H,Cg,P,M,Cc,C,hρ,hχinf,hχ2,hχc,hχ01,hχb,hχone,hcut2,hnear,
    hinside,hsep,hH,hCg,by dsimp [P]; positivity,hM,hCc,hC,A,?_,?_⟩
  · intro p hp
    have hc:=hContinuous p (hlarge' hp) (A p hp)
    exact ⟨hc.1,hc.2,(hA p hp).1,(hA p hp).2⟩
  · intro ε hε
    have hlim:Tendsto (fun p:ℝ=>C*Real.log p/p) atTop (𝓝 0):=by
      have hh:=(Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul C
      simpa only [pow_one,one_mul,add_zero,mul_zero,mul_div_assoc] using hh
    obtain ⟨P₂,hP₂⟩:=Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
    refine ⟨max P P₂,le_max_left _ _,?_⟩
    intro p hp hp₂ t i
    exact ((hA p hp).1 t i).1.trans_lt (hP₂ p ((le_max_right _ _).trans hp₂))

end PlanarArxiv.Construction
