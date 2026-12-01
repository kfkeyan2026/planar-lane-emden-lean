import ConstructionOriginalQuantifiers
import ConstructionExtractConcentrationFamily

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction ContDiff

namespace RadialPower.CenterSelection
open ReducedEquations NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell
  Matching Geometric MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
open DifferentialGeometry.LocalDegree
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- An actual concentrating positive family follows from the original isolated
nonzero-degree hypothesis. All lower and exterior bounds come from the
constructed family, with no auxiliary parameter in the resulting type. -/
theorem positive_concentration_family_of_degree {N : ℕ} [NeZero N] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (hconn : IsPreconnected Ω)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {ξstar : Fin N → E} (hadmissible : ξstar ∈ admissibleConfigurations N Ω)
    (hi : isolatedZero (canonicalDegreeField (NeZero.pos N) hΩ hb hgraph)
      ((configurationDegreeCoordinates N (NeZero.pos N)).symm ξstar))
    (hd : euclideanLocalDegree _ _ hi ≠ 0) :
    Nonempty (PositiveConcentrationFamily Ω k₀ k₁ ξstar) := by
  obtain ⟨m,l,u,σ,η,hJ,hm2,_hm,_hσ,_hσ2,hη,_hη1,_hηm,
    K,hK,_hsub,_hint,ρ,χ,H,Cg,P,M,Cc,D,hρ,_hχinf,hχ2,_hχc,_hχ01,_hχb,_hχone,
    _hχcut,_hχnear,hinside,_hsep,hH,hCg,_hP,hM,_hCc,_hD,A,_hA,Ξ,
    _hprofile,_houter,_henergy,_hpeaks,hzero,hconv⟩ :=
    original_degree_construction hΩ hb hgraph hconn hk₀ hk hadmissible hi hd
  obtain ⟨F,_hFP,_heq⟩ := extract_positive_concentration_family
    hΩ hb hgraph hJ hk₀ hk hm2 hρ hH hCg.le hη hM hK hinside hχ2.continuous A Ξ
    (fun p hp κ => (hzero p hp κ).2.2)
    (by
      intro ε hε
      obtain ⟨Q,hQ,hc⟩ := hconv ε hε
      exact ⟨Q,hQ,fun p hp hpQ κ => (hc p hp hpQ κ).1⟩)
  exact ⟨F⟩

/-- The original nondegeneracy hypothesis likewise supplies an actual
positive concentrating family with all separation bounds proved internally. -/
theorem positive_concentration_family_of_nondegenerate {N : ℕ} [NeZero N] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (hconn : IsPreconnected Ω)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {ξstar : Fin N → E} (hadmissible : ξstar ∈ admissibleConfigurations N Ω)
    (L : (Fin N → E) ≃L[ℝ] (Fin N → E))
    (hHess : HasFDerivAt (canonicalInteractionGradient hΩ hb hgraph) L.toContinuousLinearMap ξstar)
    (hcrit : canonicalInteractionGradient hΩ hb hgraph ξstar = 0) :
    Nonempty (PositiveConcentrationFamily Ω k₀ k₁ ξstar) := by
  obtain ⟨m,l,u,σ,η,hJ,hm2,_hm,_hσ,_hσ2,hη,_hη1,_hηm,
    K,hK,_hsub,_hint,ρ,χ,H,Cg,P,M,Cc,D,C,hρ,_hχinf,hχ2,_hχc,_hχ01,_hχb,_hχone,
    _hχcut,_hχnear,hinside,_hsep,hH,hCg,_hP,hM,_hCc,_hD,_hC,A,_hA,Ξ,
    _hprofile,_houter,_henergy,_hpeaks,hΞ⟩ :=
    original_nondegenerate_construction hΩ hb hgraph hconn hk₀ hk hadmissible L hHess hcrit
  have hconv : ∀ ε > 0, ∃ Q : ℝ, P ≤ Q ∧ ∀ p hp, Q ≤ p → ∀ κ,
      ‖(Ξ p hp κ : Fin N → E)-ξstar‖ < ε := by
    have hlim : Tendsto (fun p : ℝ => C*Real.log p/p) atTop (𝓝 0) := by
      have hh := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul C
      simpa only [pow_one,one_mul,add_zero,mul_zero,mul_div_assoc] using hh
    intro ε hε
    obtain ⟨Q,hQ⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    refine ⟨max P Q,le_max_left _ _,?_⟩
    intro p hp hpQ κ
    exact ((hΞ p hp κ).2.2.1).trans_lt (hQ p ((le_max_right _ _).trans hpQ))
  obtain ⟨F,_hFP,_heq⟩ := extract_positive_concentration_family
    hΩ hb hgraph hJ hk₀ hk hm2 hρ hH hCg.le hη hM hK hinside hχ2.continuous A Ξ
    (fun p hp κ => (hΞ p hp κ).2.2.2.2) hconv
  exact ⟨F⟩

end RadialPower.CenterSelection
