import PolynomialUniquenessActualBootstrap
import TubeUniquenessProjectedEquation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.TubeUniqueness
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  Residual ProjectionCell ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Every positive classical Dirichlet solution with the literal zero
moments in a uniform small polynomial tube lies in a fixed exponential
tube. Neither a projected equation nor a nonlinear estimate is assumed. -/
theorem classical_positive_polynomial_bootstrap {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr σ η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ → ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠs in 𝓝 (0 : ℝ),χ s=1) (hcut : ∀s,3*ρ ≤ s → χ s=0) :
    ∃P r C : ℝ,0 < P ∧ 0 < r ∧ 0 < C ∧
      ∀d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      ∀z : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀U V : E → ℝ,
      (∀x : closure Ω,z.1 x=U x ∧ z.2 x=V x) →
      ContDiffOn ℝ 2 U Ω → ContDiffOn ℝ 2 V Ω →
      ContinuousOn U (closure Ω) → ContinuousOn V (closure Ω) →
      EqOn U (fun _=>0) (frontier Ω) → EqOn V (fun _=>0) (frontier Ω) →
      (∀x∈Ω,0 < U x ∧ 0 < V x) →
      (∀x∈Ω,-Laplacian.laplacian U x=(V x)^d.p ∧
        -Laplacian.laplacian V x=(U x)^(d.κ*d.p)) →
      (∀μ : Fin N×Fin 2,∫x in Ω,d.testingWeight χ μ x*
        (closedDatumExtension z.1 x+closedDatumExtension z.2 x-(d.sumU x+d.sumV x))=0) →
      ‖z.1-d.closedU‖+‖z.2-d.closedV‖ ≤ r/d.p^2 →
      ‖z.1-d.closedU‖+‖z.2-d.closedV‖ ≤ C*(Real.exp (-(d.p*concentrationRate d.κ)))^η := by
  obtain ⟨P,r,C,hP,hr,hC,hBoot⟩ := actual_background_polynomial_bootstrap
    hΩ hb hg hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ hnear hcut
  refine ⟨P,r,C,hP,hr,hC,?_⟩
  intro d hp z U V hz hU2 hV2 hUc hVc hU0 hV0 hpos he horth hsmall
  have hnorm : ‖z-(d.closedU,d.closedV)‖ ≤ r/d.p^2 := by
    rw [Prod.norm_def]
    exact (max_le (le_add_of_nonneg_right (norm_nonneg (z.2-d.closedV)))
      (le_add_of_nonneg_left (norm_nonneg (z.1-d.closedU)))).trans hsmall
  exact hBoot d hp (z-(d.closedU,d.closedV)) 0 hnorm
    (classical_solution_projected_equation d χ z hz hU2 hV2 hUc hVc hU0 hV0 hpos he horth)

end RadialPower.TubeUniqueness
