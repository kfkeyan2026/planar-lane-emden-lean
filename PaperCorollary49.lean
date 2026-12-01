import PaperConstructionOriginalQuantifiers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction ContDiff
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge CenterSelection
open DifferentialGeometry.LocalDegree
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original positive compact ratio interval is sufficient: the shooting
interval and all auxiliary exponents are chosen internally. The identical
selected positive family retains scales, inner and closed-domain outer
profiles, energy measures and totals, and attained local peaks. -/
theorem corollary_4_9_degree {N : ℕ} [NeZero N] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    (hconn : IsPreconnected Ω)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {ξstar : Fin N → E} (hadmissible : ξstar ∈ admissibleConfigurations N Ω)
    (hi : isolatedZero (canonicalDegreeField (NeZero.pos N) hΩ hb (fun x hx => (hholder x hx).to_C2))
      ((configurationDegreeCoordinates N (NeZero.pos N)).symm ξstar))
    (hd : euclideanLocalDegree _ _ hi ≠ 0) :
    ∃ m l u σ η : ℝ,
      ExpansionParameterInterval k₀ k₁ m l u ∧
      2 < m ∧ 2 + σ < m ∧ 0 < σ ∧ σ ≤ 2 ∧
      0 < η ∧ η < 1 ∧ η ≤ m - 2 - σ ∧
    ∃ K : Set (Fin N → E), IsCompact K ∧ K ⊆ admissibleConfigurations N Ω ∧ ξstar ∈ interior K ∧
    ∃ ρ : ℝ, ∃ χ : ℝ → ℝ, ∃ H Cg P M Cc D : ℝ,
      0 < ρ ∧ ContDiff ℝ ∞ χ ∧ ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      (∀ s, χ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s, |χ s| ≤ 1) ∧
      (∀ s, 0 ≤ s → s ≤ ρ → χ s = 1) ∧ (∀ s, 2*ρ ≤ s → χ s = 0) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1) ∧
      (∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω) ∧
      (∀ ξ ∈ K, ∀ i j, i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
      0 ≤ H ∧ 0 < Cg ∧ 0 < P ∧ 0 < M ∧ 0 < Cc ∧ 0 < D ∧
      ∃ A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb (fun x hx => (hholder x hx).to_C2) k₀ k₁ ρ H Cg m η M Cc p χ K,
        (∀ p hp, Continuous (A p hp).force ∧ Continuous (A p hp).normalizedForce ∧
          ∀ t : Icc k₀ k₁ × K, ∀ i : Fin N,
            ‖(A p hp).normalizedForce t i-canonicalInteractionGradient hΩ hb (fun x hx => (hholder x hx).to_C2) t.2 i‖ ≤ D*Real.log p/p) ∧
        ∃ Ξ : (p : ℝ) → P ≤ p → Icc k₀ k₁ → K,
          SelectedInnerScale A Ξ ∧ SelectedOuterLimit A Ξ ξstar ∧ SelectedEnergyLimit A Ξ ξstar ∧ SelectedLocalPeaks A Ξ ∧ SelectedFixedLocalPeaks A Ξ ξstar ∧
          (∀ p hp κ,
            (∀ i, (A p hp).force (κ,Ξ p hp κ) i = 0) ∧
            (∀ j, (A p hp).c (κ,Ξ p hp κ) j = 0) ∧
            ContDiffOn ℝ 2 ((A p hp).correctedU (κ,Ξ p hp κ)) Ω ∧
            ContDiffOn ℝ 2 ((A p hp).correctedV (κ,Ξ p hp κ)) Ω ∧
            (∀ x ∈ Ω, 0 < (A p hp).correctedU (κ,Ξ p hp κ) x ∧
              0 < (A p hp).correctedV (κ,Ξ p hp κ) x) ∧
            (∀ x ∈ frontier Ω, (A p hp).correctedU (κ,Ξ p hp κ) x = 0 ∧
              (A p hp).correctedV (κ,Ξ p hp κ) x = 0) ∧
            ∀ x ∈ Ω,
              -Laplacian.laplacian ((A p hp).correctedU (κ,Ξ p hp κ)) x =
                ((A p hp).correctedV (κ,Ξ p hp κ) x)^p ∧
              -Laplacian.laplacian ((A p hp).correctedV (κ,Ξ p hp κ)) x =
                ((A p hp).correctedU (κ,Ξ p hp κ) x)^((κ : ℝ)*p)) ∧
          ∀ ε > 0, ∃ Pε : ℝ, P ≤ Pε ∧ ∀ p (hp : P ≤ p), Pε ≤ p → ∀ κ,
            ‖(Ξ p hp κ : Fin N → E)-ξstar‖ < ε ∧
            ‖WithLp.toLp 2 (Ξ p hp κ : Fin N → E)-WithLp.toLp 2 ξstar‖ < ε := by
  obtain ⟨m, l, u, σ, η, hJ, hm2, hm, hσ, hσ2, hη, hη1, hηm⟩ :=
    construction_parameter_selection hk₀ hk
  refine ⟨m, l, u, σ, η, hJ, hm2, hm, hσ, hσ2, hη, hη1, hηm, ?_⟩
  exact original_degree_positive_construction_family hΩ hb (fun x hx => (hholder x hx).to_C2) hholder hα₀ hα₀1 hconn
    hJ hk₀ hk hm hσ hσ2 hη hη1 hηm hadmissible hi hd


/-- The original positive compact ratio interval is sufficient: the shooting
interval and all auxiliary exponents are chosen internally. The identical
selected positive family retains scales, inner and closed-domain outer
profiles, energy measures and totals, and attained local peaks. -/
theorem corollary_4_9_nondegenerate {N : ℕ} [NeZero N] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    (hconn : IsPreconnected Ω)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {ξstar : Fin N → E} (hadmissible : ξstar ∈ admissibleConfigurations N Ω)
    (L : (Fin N → E) ≃L[ℝ] (Fin N → E))
    (hHess : HasFDerivAt (canonicalInteractionGradient hΩ hb (fun x hx => (hholder x hx).to_C2)) L.toContinuousLinearMap ξstar)
    (hcrit : canonicalInteractionGradient hΩ hb (fun x hx => (hholder x hx).to_C2) ξstar = 0) :
    ∃ m l u σ η : ℝ,
      ExpansionParameterInterval k₀ k₁ m l u ∧
      2 < m ∧ 2 + σ < m ∧ 0 < σ ∧ σ ≤ 2 ∧
      0 < η ∧ η < 1 ∧ η ≤ m - 2 - σ ∧
    ∃ K : Set (Fin N → E), IsCompact K ∧ K ⊆ admissibleConfigurations N Ω ∧ ξstar ∈ interior K ∧
    ∃ ρ : ℝ, ∃ χ : ℝ → ℝ, ∃ H Cg P M Cc D C : ℝ,
      0 < ρ ∧ ContDiff ℝ ∞ χ ∧ ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      (∀ s, χ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s, |χ s| ≤ 1) ∧
      (∀ s, 0 ≤ s → s ≤ ρ → χ s = 1) ∧ (∀ s, 2*ρ ≤ s → χ s = 0) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1) ∧
      (∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω) ∧
      (∀ ξ ∈ K, ∀ i j, i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
      0 ≤ H ∧ 0 < Cg ∧ 0 < P ∧ 0 < M ∧ 0 < Cc ∧ 0 < D ∧ 0 < C ∧
      ∃ A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb (fun x hx => (hholder x hx).to_C2) k₀ k₁ ρ H Cg m η M Cc p χ K,
        (∀ p hp, Continuous (A p hp).force ∧ Continuous (A p hp).normalizedForce ∧
          ∀ t : Icc k₀ k₁ × K, ∀ i : Fin N,
            ‖(A p hp).normalizedForce t i-canonicalInteractionGradient hΩ hb (fun x hx => (hholder x hx).to_C2) t.2 i‖ ≤ D*Real.log p/p) ∧
        ∃ Ξ : (p : ℝ) → P ≤ p → Icc k₀ k₁ → K,
          SelectedInnerScale A Ξ ∧ SelectedOuterLimit A Ξ ξstar ∧ SelectedEnergyLimit A Ξ ξstar ∧ SelectedLocalPeaks A Ξ ∧ SelectedFixedLocalPeaks A Ξ ξstar ∧
          ∀ p hp, ∀ κ : Icc k₀ k₁,
          (∀ i, (A p hp).force (κ,Ξ p hp κ) i = 0) ∧ (∀ j, (A p hp).c (κ,Ξ p hp κ) j = 0) ∧
          ‖(Ξ p hp κ : Fin N → E)-ξstar‖ ≤ C*Real.log p/p ∧
          ‖WithLp.toLp 2 (Ξ p hp κ : Fin N → E)-WithLp.toLp 2 ξstar‖ ≤ C*Real.log p/p ∧
          ContDiffOn ℝ 2 ((A p hp).correctedU (κ,Ξ p hp κ)) Ω ∧
          ContDiffOn ℝ 2 ((A p hp).correctedV (κ,Ξ p hp κ)) Ω ∧
          (∀ x ∈ Ω, 0 < (A p hp).correctedU (κ,Ξ p hp κ) x ∧
            0 < (A p hp).correctedV (κ,Ξ p hp κ) x) ∧
          (∀ x ∈ frontier Ω, (A p hp).correctedU (κ,Ξ p hp κ) x = 0 ∧
            (A p hp).correctedV (κ,Ξ p hp κ) x = 0) ∧
          ∀ x ∈ Ω,
            -Laplacian.laplacian ((A p hp).correctedU (κ,Ξ p hp κ)) x =
              ((A p hp).correctedV (κ,Ξ p hp κ) x)^p ∧
            -Laplacian.laplacian ((A p hp).correctedV (κ,Ξ p hp κ)) x =
              ((A p hp).correctedU (κ,Ξ p hp κ) x)^((κ : ℝ)*p) := by
  obtain ⟨m, l, u, σ, η, hJ, hm2, hm, hσ, hσ2, hη, hη1, hηm⟩ :=
    construction_parameter_selection hk₀ hk
  refine ⟨m, l, u, σ, η, hJ, hm2, hm, hσ, hσ2, hη, hη1, hηm, ?_⟩
  exact original_nondegenerate_positive_construction_family hΩ hb (fun x hx => (hholder x hx).to_C2) hholder hα₀ hα₀1 hconn
    hJ hk₀ hk hm hσ hσ2 hη hη1 hηm hadmissible L hHess hcrit

end PlanarArxiv.Construction
