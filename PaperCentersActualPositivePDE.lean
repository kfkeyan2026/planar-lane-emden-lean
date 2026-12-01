import PaperCentersZeroMultiplierPDE
import PaperCentersActualCenterValue
import CentersPositiveSystem

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge CenterSelection
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Every zero-multiplier member of the actual family is a strictly positive
solution of the original system, after one common threshold. Nonnegativity,
nontriviality, interior C2 and the PDE are all proved for that same member. -/
theorem actual_family_zero_multiplier_positive {N : ℕ} [NeZero N] {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x}
    (hconn : IsPreconnected Ω)
    {k₀ k₁ ρ H Cg m η M Cc : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hρ : 0 < ρ) (hH : 0 ≤ H)
    (hCg : 0 ≤ Cg) (hm : 2 < m) (hη : 0 < η) (hM : 0 < M)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
    (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1) :
    ∃ P : ℝ, 0 < P ∧ ∀ p : ℝ, P ≤ p →
      ∀ a : ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,
      ∀ t : Icc k₀ k₁ × K, (∀ j, a.c t j = 0) →
        ContDiffOn ℝ 2 (a.correctedU t) Ω ∧ ContDiffOn ℝ 2 (a.correctedV t) Ω ∧
        (∀ x ∈ Ω, 0 < a.correctedU t x ∧ 0 < a.correctedV t x) ∧
        (∀ x ∈ frontier Ω, a.correctedU t x = 0 ∧ a.correctedV t x = 0) ∧
        ∀ x ∈ Ω,
          -Laplacian.laplacian (a.correctedU t) x = (a.correctedV t x)^p ∧
          -Laplacian.laplacian (a.correctedV t) x = (a.correctedU t x)^((t.1 : ℝ)*p) := by
  obtain ⟨P,b,hP,hbpos,hcenter⟩ := actual_family_center_V_positive
    (Cc := Cc) (χ := χ) hk₀ hk hρ hH hCg hm hη hM hinside
  refine ⟨P,hP,?_⟩
  intro p hp a t hcz
  obtain ⟨hU2,hV2,hnon,hzero,hPDE⟩ := a.zero_multiplier_original_pde hχ hnear t hcz
  have hx : (a.d t).ξ (0 : Fin N) ∈ Ω :=
    hinside (a.d t).ξ (a.d t).hξ 0 (mem_ball_self (by positivity))
  have hne : ∃ x ∈ Ω, 0 < a.correctedU t x+a.correctedV t x := by
    refine ⟨(a.d t).ξ 0,hx,?_⟩
    have hh := hcenter p hp a t 0
    have hu := (hnon _ (subset_closure hx)).1
    linarith
  have hp0 : 0 < p := hP.trans_le hp
  have hq0 : 0 < (t.1 : ℝ)*p := mul_pos (hk₀.trans_le t.1.property.1) hp0
  have hpos := nontrivial_nonnegative_lane_emden_positive hΩ hconn hp0 hq0 hU2 hV2
    (fun x hx => (hnon x (subset_closure hx)).1)
    (fun x hx => (hnon x (subset_closure hx)).2)
    (fun x hx => (hPDE x hx).1) (fun x hx => (hPDE x hx).2) hne
  exact ⟨hU2,hV2,hpos,hzero,hPDE⟩

end PlanarArxiv.Construction
