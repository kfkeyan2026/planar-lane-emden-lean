import PaperReducedOriginalLimit
import PaperCentersActualFamilyExistence
import CentersAdmissibleNeighborhood

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction ContDiff
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge CenterSelection
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual nondegenerate centers are selected from one constructed matching
and nonlinear family, with zero common multipliers and the original rate.
This entry does not assert positivity, profile asymptotics or the degenerate
nonzero-degree alternative, which require separate full-statement gates. -/
theorem original_nondegenerate_centers_exist {N : ℕ} [NeZero N] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u σ η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hσ : 0 < σ) (hσ2 : σ ≤ 2)
    (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {ξstar : Fin N → E} (hadmissible : ξstar ∈ admissibleConfigurations N Ω)
    (L : (Fin N → E) ≃L[ℝ] (Fin N → E))
    (hHess : HasFDerivAt (canonicalInteractionGradient hΩ hb hgraph) L.toContinuousLinearMap ξstar)
    (hcrit : canonicalInteractionGradient hΩ hb hgraph ξstar = 0) :
    ∃ K : Set (Fin N → E), IsCompact K ∧ K ⊆ admissibleConfigurations N Ω ∧ ξstar ∈ interior K ∧
    ∃ ρ : ℝ, ∃ χ : ℝ → ℝ, ∃ H Cg P M Cc D C : ℝ,
      0 < ρ ∧ ContDiff ℝ ∞ χ ∧ ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      (∀ s, χ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s, |χ s| ≤ 1) ∧
      (∀ s, 0 ≤ s → s ≤ ρ → χ s = 1) ∧ (∀ s, 2*ρ ≤ s → χ s = 0) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1) ∧
      (∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω) ∧
      (∀ ξ ∈ K, ∀ i j, i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
      0 ≤ H ∧ 0 < Cg ∧ 0 < P ∧ 0 < M ∧ 0 < Cc ∧ 0 < D ∧ 0 < C ∧
      ∃ A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,
        (∀ p hp, Continuous (A p hp).force ∧ Continuous (A p hp).normalizedForce ∧
          ∀ t : Icc k₀ k₁ × K, ∀ i : Fin N,
            ‖(A p hp).normalizedForce t i-canonicalInteractionGradient hΩ hb hgraph t.2 i‖ ≤ D*Real.log p/p) ∧
        ∀ p hp, ∀ κ : Icc k₀ k₁, ∃ ξ : K,
          (∀ i, (A p hp).force (κ,ξ) i = 0) ∧ (∀ j, (A p hp).c (κ,ξ) j = 0) ∧
          ‖(ξ : Fin N → E)-ξstar‖ ≤ C*Real.log p/p ∧
          ‖WithLp.toLp 2 (ξ : Fin N → E)-WithLp.toLp 2 ξstar‖ ≤ C*Real.log p/p := by
  obtain ⟨r,_hr,hK,hsub,hint⟩ := admissible_euclidean_closedBall hΩ hadmissible
  let K := configurationCoordinates N '' closedBall ((configurationCoordinates N).symm ξstar) r
  change IsCompact K at hK
  change K ⊆ admissibleConfigurations N Ω at hsub
  change ξstar ∈ interior K at hint
  obtain ⟨ρ,χ,H,Cg,P₀,M,Cc,D,hρ,hχinf,hχ2,hχc,hχ01,hχb,hχone,hχcut,hχnear,
    hinside,hsep,hH,hCg,hP₀,hM,hCc,hD,A₀,hA₀,_huniform⟩ :=
    original_reduced_limit hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hK hsub hσ hσ2 hη hη1 hηm
  have hA : ∀ p hp, Continuous (A₀ p hp).normalizedForce ∧
      (∀ t : Icc k₀ k₁ × K, ∀ i : Fin N,
        ‖(A₀ p hp).normalizedForce t i-canonicalInteractionGradient hΩ hb hgraph t.2 i‖ ≤ D*Real.log p/p ∧
        ((A₀ p hp).force t i = 0 ↔ ∀ j : Fin 2, (A₀ p hp).c t (i,j) = 0)) ∧
      ∀ t : Icc k₀ k₁ × K, 0 < canonicalOuterCoefficientU t.1*canonicalOuterCoefficientV t.1 := by
    intro p hp
    exact ⟨(hA₀ p hp).2.1,(hA₀ p hp).2.2.1,fun t => ((hA₀ p hp).2.2.2 t).2⟩
  obtain ⟨P,C,hPP₀,hP,hC,hExists⟩ := actual_reduced_family_nondegenerate_existence
    hΩ hb hgraph hP₀ hD A₀ hA hint L hHess hcrit
  let A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K :=
    fun p hp => A₀ p (hPP₀.trans hp)
  refine ⟨K,hK,hsub,hint,ρ,χ,H,Cg,P,M,Cc,D,C,hρ,hχinf,hχ2,hχc,hχ01,hχb,hχone,hχcut,hχnear,
    hinside,hsep,hH,hCg,hP,hM,hCc,hD,hC,A,?_,?_⟩
  · intro p hp
    exact ⟨(hA₀ p (hPP₀.trans hp)).1,(hA₀ p (hPP₀.trans hp)).2.1,
      fun t i => ((hA₀ p (hPP₀.trans hp)).2.2.1 t i).1⟩
  · exact hExists

end PlanarArxiv.Construction
