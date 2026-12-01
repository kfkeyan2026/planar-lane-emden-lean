import PaperCentersOriginalOuter
import PaperConstructionSelectedEnergy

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

/-- The identical selected positive family satisfies exact scales, inner
C2, outer closed-domain C1, energy weak-measure limits and total energy.
The local-maximum conclusion is assembled separately. -/
theorem original_degree_positive_profile_energy_family {N : ℕ} [NeZero N] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    (hconn : IsPreconnected Ω)
    {k₀ k₁ m l u σ η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hσ : 0 < σ) (hσ2 : σ ≤ 2)
    (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {ξstar : Fin N → E} (hadmissible : ξstar ∈ admissibleConfigurations N Ω)
    (hi : isolatedZero (canonicalDegreeField (NeZero.pos N) hΩ hb hgraph)
      ((configurationDegreeCoordinates N (NeZero.pos N)).symm ξstar))
    (hd : euclideanLocalDegree _ _ hi ≠ 0) :
    ∃ K : Set (Fin N → E), IsCompact K ∧ K ⊆ admissibleConfigurations N Ω ∧ ξstar ∈ interior K ∧
    ∃ ρ : ℝ, ∃ χ : ℝ → ℝ, ∃ H Cg P M Cc D : ℝ,
      0 < ρ ∧ ContDiff ℝ ∞ χ ∧ ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      (∀ s, χ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s, |χ s| ≤ 1) ∧
      (∀ s, 0 ≤ s → s ≤ ρ → χ s = 1) ∧ (∀ s, 2*ρ ≤ s → χ s = 0) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1) ∧
      (∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω) ∧
      (∀ ξ ∈ K, ∀ i j, i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
      0 ≤ H ∧ 0 < Cg ∧ 0 < P ∧ 0 < M ∧ 0 < Cc ∧ 0 < D ∧
      ∃ A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,
        (∀ p hp, Continuous (A p hp).force ∧ Continuous (A p hp).normalizedForce ∧
          ∀ t : Icc k₀ k₁ × K, ∀ i : Fin N,
            ‖(A p hp).normalizedForce t i-canonicalInteractionGradient hΩ hb hgraph t.2 i‖ ≤ D*Real.log p/p) ∧
        ∃ Ξ : (p : ℝ) → P ≤ p → Icc k₀ k₁ → K,
          SelectedInnerScale A Ξ ∧ SelectedOuterLimit A Ξ ξstar ∧ SelectedEnergyLimit A Ξ ξstar ∧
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
  obtain ⟨K,hK,hsub,hint,ρ,χ,H,Cg,P,M,Cc,D,hρ,hχinf,hχ2,hχc,hχ01,hχb,hχone,hχcut,hχnear,
    hinside,hsep,hH,hCg,hP,hM,hCc,hD,A,hA,Ξ,hprofile,houter,hzero,hconv⟩ :=
    original_degree_positive_inner_scale_outer_family hΩ hb hgraph hholder hα₀ hα₀1 hconn hJ hk₀ hk hm hσ hσ2 hη hη1 hηm
      hadmissible hi hd
  have hcenters : ∀ δ > 0, ∃ Q : ℝ, P ≤ Q ∧ ∀ p hp, Q ≤ p → ∀ κ,
      ‖(Ξ p hp κ : Fin N → E)-ξstar‖ < δ := by
    intro δ hδ
    obtain ⟨Q,hQ,hh⟩ := hconv δ hδ
    exact ⟨Q,hQ,fun p hp hpQ κ => (hh p hp hpQ κ).1⟩
  have henergy := actual_selected_energy_limit hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk
    (by linarith : 2 < m) hρ hH hCg.le hK hinside hsep hη hM
    (hχ2.of_le (by norm_num)) hχnear A Ξ hprofile hcenters
    (fun p hp κ => (hzero p hp κ).2.1)
  exact ⟨K,hK,hsub,hint,ρ,χ,H,Cg,P,M,Cc,D,hρ,hχinf,hχ2,hχc,hχ01,hχb,hχone,hχcut,hχnear,
    hinside,hsep,hH,hCg,hP,hM,hCc,hD,A,hA,Ξ,hprofile,houter,henergy,hzero,hconv⟩

/-- The identical selected positive family satisfies exact scales, inner
C2, outer closed-domain C1, energy weak-measure limits and total energy.
The local-maximum conclusion is assembled separately. -/
theorem original_nondegenerate_positive_profile_energy_family {N : ℕ} [NeZero N] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    (hconn : IsPreconnected Ω)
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
        ∃ Ξ : (p : ℝ) → P ≤ p → Icc k₀ k₁ → K,
          SelectedInnerScale A Ξ ∧ SelectedOuterLimit A Ξ ξstar ∧ SelectedEnergyLimit A Ξ ξstar ∧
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
  obtain ⟨K,hK,hsub,hint,ρ,χ,H,Cg,P,M,Cc,D,C,hρ,hχinf,hχ2,hχc,hχ01,hχb,hχone,hχcut,hχnear,
    hinside,hsep,hH,hCg,hP,hM,hCc,hD,hC,A,hA,Ξ,hprofile,houter,hΞ⟩ :=
    original_nondegenerate_positive_inner_scale_outer_family hΩ hb hgraph hholder hα₀ hα₀1 hconn hJ hk₀ hk hm hσ hσ2 hη hη1 hηm
      hadmissible L hHess hcrit
  have hcenters : ∀ δ > 0, ∃ Q : ℝ, P ≤ Q ∧ ∀ p hp, Q ≤ p → ∀ κ,
      ‖(Ξ p hp κ : Fin N → E)-ξstar‖ < δ := by
    have hlim : Tendsto (fun p : ℝ => C*Real.log p/p) atTop (𝓝 0) := by
      have hh := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul C
      simpa only [pow_one,one_mul,add_zero,mul_zero,mul_div_assoc] using hh
    intro δ hδ
    obtain ⟨Q,hQ⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
    refine ⟨max P Q,le_max_left _ _,?_⟩
    intro p hp hpQ κ
    exact ((hΞ p hp κ).2.2.1).trans_lt (hQ p ((le_max_right _ _).trans hpQ))
  have henergy := actual_selected_energy_limit hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk
    (by linarith : 2 < m) hρ hH hCg.le hK hinside hsep hη hM
    (hχ2.of_le (by norm_num)) hχnear A Ξ hprofile hcenters
    (fun p hp κ => (hΞ p hp κ).2.1)
  exact ⟨K,hK,hsub,hint,ρ,χ,H,Cg,P,M,Cc,D,C,hρ,hχinf,hχ2,hχc,hχ01,hχb,hχone,hχcut,hχnear,
    hinside,hsep,hH,hCg,hP,hM,hCc,hD,hC,A,hA,Ξ,hprofile,houter,henergy,hΞ⟩

end PlanarArxiv.Construction
