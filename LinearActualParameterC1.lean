import LinearActualParameterOperator
import LinearCoupledC1Continuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction
namespace RadialPower.LinearInverse
open ProjectedLinear Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The same actual projected inverse varies continuously in the true
closed-domain C1 topology, for continuous forcing in the closed-domain
uniform norm, jointly in configuration and kappa at each fixed p. -/
theorem actual_matching_solution_operator_C1_continuous {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l r ρ H Cg Cr σ η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l r) (hk₀ : 0<k₀) (hk : k₀≤k₁)
    (hm : 2+σ < m) (hρ : 0<ρ) (hH : 0≤H) (hCg : 0≤Cg) (hCr : 0≤Cr)
    {K : Set (Fin N→E)} (hK : IsCompact K)
    (hinside : ∀ ξ∈K,∀ i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ ξ∈K,∀ i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0<σ) (hσ2 : σ≤2) (hη : 0<η) (hη1 : η<1) (hηm : η < m-2)
    {χ : ℝ→ℝ} (hχb : ∀ s,|χ s|≤1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠ s in 𝓝 (0:ℝ),χ s=1) (hcut : ∀ s,3*ρ ≤ s → χ s=0) :
    ∃ G : (closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ),
      IsCompactOperator G ∧ ClosedDirichletGraph G ∧
      ∃ P : ℝ,0<P ∧ ∀ p : ℝ,P≤p →
      ∀ d : (Icc k₀ k₁ × K)→ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
      (∀ t,(d t).p=p) → (∀ t,(d t).κ=t.1) → (∀ t,(d t).ξ=t.2) →
      (∀ t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2‖≤1) →
      ∃ A B : (Icc k₀ k₁ × K)→closure Ω →ᵇ ℝ,
      ∃ Q : (Icc k₀ k₁ × K)→(Fin N×Fin 2)→closure Ω →ᵇ ℝ,
      Continuous A ∧ Continuous B ∧ (∀ j,Continuous (fun t=>Q t j)) ∧
      (∀ t (x : closure Ω),A t x=(d t).potentialU x ∧ B t x=(d t).potentialV x) ∧
      (∀ t j (x : closure Ω),Q t j x=(d t).testingWeight χ j x) ∧
      let S := fun t=>finiteSolutionOperator G
        (ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) (A t))
        (ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) (B t))
        (finiteClosedSource (Q t)) (finiteClosedOrthogonality hΩ hb (Q t))
      Continuous S ∧ (∀ t (f g : closure Ω →ᵇ ℝ),
        let z:=S t (f,g)
        (d t).Solution χ (closedDatumExtension f) (closedDatumExtension g)
          (closedDatumExtension z.1.1) (closedDatumExtension z.1.2) z.2) ∧
      ∀ F H : (Icc k₀ k₁ × K)→closure Ω →ᵇ ℝ,Continuous F → Continuous H →
      ∀ t₀ : Icc k₀ k₁ × K,
      let Z:=fun t=>S t (F t,H t)
      (∀ t,ContDiffOn ℝ 1 (closedDatumExtension (Z t).1.1) (closure Ω) ∧
        ContDiffOn ℝ 1 (closedDatumExtension (Z t).1.2) (closure Ω)) ∧
      ∀ ε>0,∀ᶠ t in 𝓝 t₀,∀ x∈closure Ω,
        |closedDatumExtension (Z t).1.1 x-closedDatumExtension (Z t₀).1.1 x|+
        ‖fderivWithin ℝ (closedDatumExtension (Z t).1.1) (closure Ω) x-
          fderivWithin ℝ (closedDatumExtension (Z t₀).1.1) (closure Ω) x‖+
        (|closedDatumExtension (Z t).1.2 x-closedDatumExtension (Z t₀).1.2 x|+
        ‖fderivWithin ℝ (closedDatumExtension (Z t).1.2) (closure Ω) x-
          fderivWithin ℝ (closedDatumExtension (Z t₀).1.2) (closure Ω) x‖)<ε := by
  obtain ⟨G,hGc,hG,P,hP,hmain⟩ := actual_matching_solution_operator_continuous hΩ hb hgraph
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hcut
  refine ⟨G,hGc,hG,P,hP,?_⟩
  intro p hp d hdp hdk hdx htube
  obtain ⟨A,B,Q,hAc,hBc,hQc,hAB,hQ,hSc,hSpec⟩ := hmain p hp d hdp hdk hdx htube
  refine ⟨A,B,Q,hAc,hBc,hQc,hAB,hQ,hSc,hSpec,?_⟩
  intro F H hF hH' t₀
  let S := fun t=>finiteSolutionOperator G
    (ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) (A t))
    (ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) (B t))
    (finiteClosedSource (Q t)) (finiteClosedOrthogonality hΩ hb (Q t))
  let Z := fun t=>S t (F t,H t)
  have hZ : Continuous Z := hSc.clm_apply (hF.prodMk hH')
  exact continuous_coupled_family_C1_continuousAt hΩ hb hgraph A B F H
    (fun t=>(Z t).1.1) (fun t=>(Z t).1.2) Q (fun t=>(Z t).2)
    (fun t=>(d t).potentialU) (fun t=>(d t).potentialV) (fun t=>(d t).testingWeight χ)
    (fun t x=>(hAB t x).1) (fun t x=>(hAB t x).2) hQ
    (fun t=>hSpec t (F t) (H t))
    hAc.continuousAt hBc.continuousAt hF.continuousAt hH'.continuousAt
    hZ.fst.fst.continuousAt hZ.fst.snd.continuousAt
    (fun j=>(hQc j).continuousAt) hZ.snd.continuousAt

end RadialPower.LinearInverse
