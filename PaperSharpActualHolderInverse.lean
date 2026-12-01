import PaperSharpActualFixedHolderBound
import PaperSharpActualPrescribedOperator
import PaperSharpActualPrescribedSolution

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction NNReal
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.SharpInverse RadialPower.SharpSchauder
open BoundaryGeometry BoundaryGeometry.HolderGeometry
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
open SharpSchauder DifferentialGeometry.Analysis.Schauder ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The same actual prescribed-moment inverse has fixed-background Holder
bounds for all original data, derived internally from the actual nonlinear
correction. Both the continuous inverse and its Holder upgrade are supplied.
This is an operator-and-estimate endpoint; the separately bundled function
space isomorphism and original full-gate packaging are not asserted here. -/
theorem actual_sharp_prescribed_holder_inverse {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    {k₀ k₁ m l t ρ H Cg Cr σ η M : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l t) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η < m-2) (hM : 0 < M)
    {χ : ℝ → ℝ} (hχb : ∀ s, |χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1) (hone : ∀ s, 0 ≤ s → s ≤ ρ → χ s = 1)
    (hcut : ∀ s, 3*ρ ≤ s → χ s = 0) :
    ∃ P : ℝ, 0 < P ∧
      ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K, P ≤ d.p →
      ∀ z : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ),
      ‖z‖ ≤ M*(Real.exp (-(d.p*concentrationRate d.κ)))^η →
      ∀ {C₀ : ℝ} (a : ActualNonlinearCorrection d χ η C₀),
      EqOn (closedDatumExtension z.1) a.φ (closure Ω) →
      EqOn (closedDatumExtension z.2) a.ψ (closure Ω) →
      2 < d.p → 2 < d.κ*d.p → ∀ {α : ℝ≥0} (hα : 0 < α), α < 1 → α ≤ α₀ →
      ∃ S : (((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ)) →L[ℝ]
        (((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ)),
      (∀ h, d.SharpSolution z χ (closedDatumExtension h.1.1) (closedDatumExtension h.1.2)
        (closedDatumExtension (S h).1.1) (closedDatumExtension (S h).1.2) (S h).2 h.2 ∧
        ∀ u v c, d.SharpSolution z χ (closedDatumExtension h.1.1) (closedDatumExtension h.1.2)
          u v c h.2 → EqOn u (closedDatumExtension (S h).1.1) (closure Ω) ∧
          EqOn v (closedDatumExtension (S h).1.2) (closure Ω) ∧ c = (S h).2) ∧
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ h : AugmentedHolderData Ω α (Fin N × Fin 2),
        let t := S (augmentedHolderInclusion hα h)
        ActualC2HolderBound (α : ℝ) (closure Ω) (closedDatumExtension t.1.1) (A*‖h‖) ∧
        ActualC2HolderBound (α : ℝ) (closure Ω) (closedDatumExtension t.1.2) (B*‖h‖) := by
  obtain ⟨P,hP,hInv⟩ := actual_sharp_prescribed_moment_operator hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk
    hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hM hχb hχ hnear hone hcut
  refine ⟨P,hP,?_⟩
  intro d hd z hz C₀ a hzφ hzψ hp hq α hα hα1 hle
  obtain ⟨S,hS⟩ := hInv d hd z hz
  refine ⟨S,hS,?_⟩
  exact actual_fixed_holder_bound_of_continuous_inverse d a z hzφ hzψ hp hq
    (hχ.of_le (by norm_num)) hnear hholder hα hα1 hle S (fun h => (hS h).1)

end PlanarArxiv.Construction
