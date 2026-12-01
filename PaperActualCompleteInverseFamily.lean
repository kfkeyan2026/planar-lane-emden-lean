import PaperAllSpacesOperatorContinuity
import PaperActualInverseConclusion
import PaperActualParameterOperator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction ENNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.ProjectedLinear RadialPower.LinearInverse
open ProjectedLinear Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- One common threshold and constant, and the same actual inverse family,
give all original estimates, uniqueness, H01 and every finite W2,r together
with operator continuity in all these spaces and of the common multipliers.
The following original-domain wrapper will also construct the background family. -/
theorem actual_matching_inverse_all_conclusions {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀ x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {k₀ k₁ m l r ρ H Cg Cr σ η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l r) (hk₀ : 0<k₀) (hk : k₀≤k₁)
    (hm : 2+σ < m) (hρ : 0<ρ) (hH : 0≤H) (hCg : 0≤Cg) (hCr : 0≤Cr)
    {K : Set (Fin N→E)} (hK : IsCompact K)
    (hinside : ∀ ξ∈K,∀ i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ ξ∈K,∀ i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0<σ) (hσ2 : σ≤2) (hη : 0<η) (hη1 : η<1) (hηm : η < m-2)
    {χ : ℝ→ℝ} (hχb : ∀ s,|χ s|≤1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠ s in 𝓝 (0:ℝ),χ s=1) (hcut : ∀ s,3*ρ ≤ s → χ s=0) :
    ∃ P C : ℝ,0<P ∧ 0<C ∧ ∀ p : ℝ,P≤p →
      ∀ d : (Icc k₀ k₁ × K)→ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
      (∀ t,(d t).p=p) → (∀ t,(d t).κ=t.1) → (∀ t,(d t).ξ=t.2) →
      (∀ t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2‖≤1) →
      ∃ S : (Icc k₀ k₁ × K) →
        ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ]
        (((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin N×Fin 2→ℝ)),
        FullInverseOperatorContinuity S ∧
        ∀ t (f g : closure Ω →ᵇ ℝ),
          (d t).InverseConclusion χ σ η C (closedDatumExtension f) (closedDatumExtension g)
            (closedDatumExtension (S t (f,g)).1.1) (closedDatumExtension (S t (f,g)).1.2)
            (S t (f,g)).2 := by
  obtain ⟨PC,C,hPC,hC,hfacts⟩ := actual_solution_all_conclusions hΩ hb hgraph hholder hα hα1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hcut
  obtain ⟨G,_hGc,_hG,PI,hPI,hmain⟩ := actual_matching_solution_operator_continuous hΩ hb hgraph hholder hα hα1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hcut
  refine ⟨PC+PI,C,by positivity,hC,?_⟩
  intro p hp d hdp hdk hdx htube
  have hpI : PI≤p := by linarith
  have hpC : PC≤p := by linarith
  obtain ⟨A,B,Q,hAc,hBc,hQc,hAB,hQ,hSc,hSpec⟩ := hmain p hpI d hdp hdk hdx htube
  let S := fun t=>finiteSolutionOperator G
    (ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) (A t))
    (ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) (B t))
    (finiteClosedSource (Q t)) (finiteClosedOrthogonality hΩ hb (Q t))
  refine ⟨S,?_,?_⟩
  · exact coupled_inverse_all_function_spaces_continuous hΩ hb hgraph A B Q S
      (fun t=>(d t).potentialU) (fun t=>(d t).potentialV) (fun t=>(d t).testingWeight χ)
      (fun t x=>(hAB t x).1) (fun t x=>(hAB t x).2) hQ
      (fun t h=>hSpec t h.1 h.2) hAc hBc hQc hSc
  · intro t f g
    exact hfacts (d t) (by simpa only [hdp t] using hpC) _ _ _ _ _
      (closedDatumExtension f).continuous.continuousOn
      (closedDatumExtension g).continuous.continuousOn (hSpec t f g)

end PlanarArxiv.Construction
