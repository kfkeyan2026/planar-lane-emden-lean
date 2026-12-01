import PaperCentersOriginalDegree
import PaperCentersOriginalNondegenerate
import PaperCentersActualPositivePDE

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
open DifferentialGeometry.LocalDegree
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Positive original PDE solutions selected from the same actual family under
nonzero local degree, with one threshold uniform in kappa and uniform centers.
Profile and scale assertions require their separately verified estimates. -/
theorem original_degree_positive_family {N : ℕ} [NeZero N] {Ω : Set E}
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
  obtain ⟨K,hK,hsub,hint,ρ,χ,H,Cg,P₀,M,Cc,D,hρ,hχinf,hχ2,hχc,hχ01,hχb,hχone,hχcut,hχnear,
    hinside,hsep,hH,hCg,hP₀,hM,hCc,hD,A₀,hA₀,Ξ₀,hzero,hconv⟩ :=
    original_degree_centers_exist hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hσ hσ2 hη hη1 hηm
      hadmissible hi hd
  obtain ⟨P₁,_hP₁,hpositive⟩ := actual_family_zero_multiplier_positive
    (Cc := Cc) hconn hk₀ hk hρ hH hCg.le (show 2 < m by linarith) hη hM hinside
    (hχ2.of_le (by norm_num)) hχnear
  let P := max P₀ P₁
  have hPP₀ : P₀ ≤ P := le_max_left _ _
  have hPP₁ : P₁ ≤ P := le_max_right _ _
  let A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K :=
    fun p hp => A₀ p (hPP₀.trans hp)
  let Ξ : (p : ℝ) → P ≤ p → Icc k₀ k₁ → K := fun p hp κ => Ξ₀ p (hPP₀.trans hp) κ
  refine ⟨K,hK,hsub,hint,ρ,χ,H,Cg,P,M,Cc,D,hρ,hχinf,hχ2,hχc,hχ01,hχb,hχone,hχcut,hχnear,
    hinside,hsep,hH,hCg,hP₀.trans_le hPP₀,hM,hCc,hD,A,?_,Ξ,?_,?_⟩
  · intro p hp
    exact hA₀ p (hPP₀.trans hp)
  · intro p hp κ
    have hz := hzero p (hPP₀.trans hp) κ
    exact ⟨hz.1,hz.2,hpositive p (hPP₁.trans hp) (A p hp) (κ,Ξ p hp κ) hz.2⟩
  · intro ε hε
    obtain ⟨Q,_hQ,hbound⟩ := hconv ε hε
    refine ⟨max P Q,le_max_left _ _,?_⟩
    intro p hp hpp κ
    exact hbound p (hPP₀.trans hp) ((le_max_right _ _).trans hpp) κ

/-- Nondegenerate centers and their two norm rates are preserved when the same
selected corrected solution is proved strictly positive on the domain. -/
theorem original_nondegenerate_positive_family {N : ℕ} [NeZero N] {Ω : Set E}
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
        ∀ p hp, ∀ κ : Icc k₀ k₁, ∃ ξ : K,
          (∀ i, (A p hp).force (κ,ξ) i = 0) ∧ (∀ j, (A p hp).c (κ,ξ) j = 0) ∧
          ‖(ξ : Fin N → E)-ξstar‖ ≤ C*Real.log p/p ∧
          ‖WithLp.toLp 2 (ξ : Fin N → E)-WithLp.toLp 2 ξstar‖ ≤ C*Real.log p/p ∧
          ContDiffOn ℝ 2 ((A p hp).correctedU (κ,ξ)) Ω ∧
          ContDiffOn ℝ 2 ((A p hp).correctedV (κ,ξ)) Ω ∧
          (∀ x ∈ Ω, 0 < (A p hp).correctedU (κ,ξ) x ∧
            0 < (A p hp).correctedV (κ,ξ) x) ∧
          (∀ x ∈ frontier Ω, (A p hp).correctedU (κ,ξ) x = 0 ∧
            (A p hp).correctedV (κ,ξ) x = 0) ∧
          ∀ x ∈ Ω,
            -Laplacian.laplacian ((A p hp).correctedU (κ,ξ)) x =
              ((A p hp).correctedV (κ,ξ) x)^p ∧
            -Laplacian.laplacian ((A p hp).correctedV (κ,ξ)) x =
              ((A p hp).correctedU (κ,ξ) x)^((κ : ℝ)*p) := by
  obtain ⟨K,hK,hsub,hint,ρ,χ,H,Cg,P₀,M,Cc,D,C,hρ,hχinf,hχ2,hχc,hχ01,hχb,hχone,hχcut,hχnear,
    hinside,hsep,hH,hCg,hP₀,hM,hCc,hD,hC,A₀,hA₀,hzero⟩ :=
    original_nondegenerate_centers_exist hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hσ hσ2 hη hη1 hηm
      hadmissible L hHess hcrit
  obtain ⟨P₁,_hP₁,hpositive⟩ := actual_family_zero_multiplier_positive
    (Cc := Cc) hconn hk₀ hk hρ hH hCg.le (show 2 < m by linarith) hη hM hinside
    (hχ2.of_le (by norm_num)) hχnear
  let P := max P₀ P₁
  have hPP₀ : P₀ ≤ P := le_max_left _ _
  have hPP₁ : P₁ ≤ P := le_max_right _ _
  let A : (p : ℝ) → P ≤ p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K :=
    fun p hp => A₀ p (hPP₀.trans hp)
  refine ⟨K,hK,hsub,hint,ρ,χ,H,Cg,P,M,Cc,D,C,hρ,hχinf,hχ2,hχc,hχ01,hχb,hχone,hχcut,hχnear,
    hinside,hsep,hH,hCg,hP₀.trans_le hPP₀,hM,hCc,hD,hC,A,?_,?_⟩
  · intro p hp
    exact hA₀ p (hPP₀.trans hp)
  · intro p hp κ
    obtain ⟨ξ,hforce,hc,hsup,heucl⟩ := hzero p (hPP₀.trans hp) κ
    exact ⟨ξ,hforce,hc,hsup,heucl,hpositive p (hPP₁.trans hp) (A p hp) (κ,ξ) hc⟩

end PlanarArxiv.Construction
