import PaperTransportActualMatching
import TransportTestingCutoff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
open ProjectedLinear Residual RadialShooting ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The multiplier-transport clause on the actual canonical matching branch.
The original 13rho/4 and 7rho/2 cutoff plateaux are retained. The genuine
parameter/spatial curve derivative has a uniform star norm and L1 bound;
no matching derivative or multiplier derivative estimate is a premise. -/
theorem actual_matching_transport_testing {n : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {K : Set (Fin n → E)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations n Ω)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : σ ≤ 2)
    (hsep : ∀ ξ ∈ K, ∀ i k, i ≠ k → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ k) (4*ρ)))
    {χ ζ : ℝ → ℝ} (hχ : Continuous χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hχcut : ∀ r, 2*ρ ≤ r → χ r = 0)
    (hζone : ∀ r, 0 ≤ r → r ≤ 13*ρ/4 → ζ r = 1)
    (hζcut : ∀ r, 7*ρ/2 ≤ r → ζ r = 0) :
    let R := canonicalRobin hΩ hb hgraph
    let G := fun x ξ => canonicalGreen hΩ hb hgraph (x,ξ)
    ∃ (U : Set (Fin n → E)) (P C : ℝ), IsOpen U ∧ K ⊆ U ∧
      closure U ⊆ admissibleConfigurations n Ω ∧ 0 < P ∧ 0 < C ∧
      ∀ p κ : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
      1 < p ∧ 1 < κ*p ∧ ∃ z : (Fin n → E) → (Fin n → ℝ×ℝ),
      ContDiffOn ℝ 1 z U ∧
      (∀ ξ ∈ U, matchingSystem p κ R G ξ (z ξ) = 0 ∧
        ‖z ξ-leadingConfiguration κ R G ξ‖ < 1) ∧
      ∀ ξ ∈ K, ∀ i : Fin n, ∀ j : Fin 2, ∀ v : Fin n → E, ‖v‖ ≤ 1 →
        let δ := fun k => Real.exp (-physicalMatchingL p κ z k ξ)
        ∃ Qdot : E → ℝ, Continuous Qdot ∧ Integrable Qdot ∧
          (∀ x : E, HasDerivAt (fun t : ℝ => translationTestingWeight χ
            (Real.exp (-physicalMatchingL p κ z i (ξ+t • v))) ((ξ+t • v) i) j
            (x+t • configurationTransportVelocity ζ ξ v x)) (Qdot x) 0) ∧
          starGauge Ω (residualWeight σ δ ξ) Qdot + (∫ x in Ω, |Qdot x|) ≤ C := by
  dsimp only
  obtain ⟨U,P,A,hU,hKU,hUc,hP,hA,hbranch⟩ := actual_differentiated_matching hΩ hb hgraph hk₀ hk hK hsub
  let I : ℝ := ∫ y : E, Real.exp (equalProfile ‖y‖)
  have hI : 0 ≤ I := integral_nonneg (fun _ => (Real.exp_pos _).le)
  refine ⟨U,P,2304*A+9*A*I+1,hU,hKU,hUc,hP,by positivity,?_⟩
  intro p κ hp hκ
  obtain ⟨hp1,hq1,z,hzOn,hz,hder⟩ := hbranch p κ hp hκ
  refine ⟨hp1,hq1,z,hzOn,?_,?_⟩
  · intro ξ hξ
    exact ⟨(hz ξ hξ).2.1,(hz ξ hξ).2.2.1⟩
  · intro ξ hξ i j v hv
    let L := physicalMatchingL p κ z i
    let δ := fun k => Real.exp (-physicalMatchingL p κ z k ξ)
    have hc := (hz ξ (hKU hξ)).1
    have hcoord : ContDiffAt ℝ 1 (fun η => (z η i).1) ξ :=
      ((contDiffAt_apply ℝ (ℝ×ℝ) i (z ξ)).comp ξ hc).fst
    have hL : DifferentiableAt ℝ L ξ := by
      exact (hcoord.differentiableAt (by norm_num)).const_add (p*concentrationRate κ)
    have hLA : ‖fderiv ℝ L ξ‖ ≤ A := by
      have hh := hder ξ hξ i
      have hn : 0 ≤ p^2*‖fderiv ℝ (physicalMatchingS p κ z i) ξ‖ := by positivity
      exact (le_add_of_nonneg_right hn).trans hh
    obtain ⟨Qdot,hQc,hQder,hQi,hQs,hQl⟩ := translated_testing_weight_estimates hL.hasFDerivAt
      hχ hχb hLA hσ δ (fun _ => Real.exp_pos _) i j rfl v hv Ω
    refine ⟨Qdot,hQc,hQi,?_,?_⟩
    · intro x
      have hval : Qdot x = (fderiv ℝ L ξ v)*scaledTestingDilation χ (Real.exp (-L ξ)) (ξ i) j x :=
        (hQder x).unique (translated_testing_weight_hasDerivAt hL.hasFDerivAt χ i j v x)
      rw [hval]
      exact cutoff_testing_weight_hasDerivAt hL.hasFDerivAt hρ hχcut i j v x _
        (fun hx => configurationTransportVelocity_on_core hρ (hsep ξ hξ) hζone hζcut v i hx)
    · dsimp only [I] at *
      linarith

end PlanarArxiv.Construction
