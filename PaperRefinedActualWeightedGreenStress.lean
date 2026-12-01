import RefinedActualWeightedGreenStress
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperRefinedWeightedGreenC1
import PaperRefinedExactCoefficientRegularity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen ProjectionCell ProjectedLinear Geometric
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual finite-exponent coefficients give the exact normalized weighted
Green stress and its genuine center derivative on the same matching germ.
Neither coefficient positivity nor its C1 regularity is an input. -/
theorem uniform_actual_weighted_green_stress_C1 {N:ℕ} {Ω:Set E}
    [CompactSpace (closure Ω)] (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N Ω) {ρ:ℝ} (hρ:0<ρ)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃P B b:ℝ,1<P ∧ 0<B ∧ 0<b ∧
      ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→∀hp:1<p,∀hq:1<κ*p,
      ∀z:(Fin N→E)→Fin N→ℝ×ℝ,∀ξ∈K,
      (∀ᶠ y in 𝓝 ξ,‖z y-leadingConfiguration κ (canonicalRobin hΩ hb hg)
        (fun x q=>canonicalGreen hΩ hb hg (x,q)) y‖≤1 ∧
        matchingSystem p κ (canonicalRobin hΩ hb hg)
          (fun x q=>canonicalGreen hΩ hb hg (x,q)) y (z y)=0) →
      let α := fun y j=>exactOuterAlpha p κ (z y j).1 (z y j).2 hp hq
      let β := fun y j=>exactOuterBeta p κ (z y j).1 (z y j).2 hp hq
      ∀i,
      let F := fun y:Fin N→E=>(α y i*β y i)⁻¹ • circleStressFlux (y i) (3*ρ)
        (DeGiorgi.smoothGradField (canonicalWeightedGreenSum hΩ hb hg y (α y)))
        (DeGiorgi.smoothGradField (canonicalWeightedGreenSum hΩ hb hg y (β y)))
      b≤α ξ i ∧ b≤β ξ i ∧ |α ξ i|+|β ξ i|≤B ∧
        ContDiffAt ℝ 1 F ξ ∧
        F ξ=canonicalWeightedReducedField hΩ hb hg ξ (α ξ) (β ξ) i ∧
        F =ᶠ[𝓝 ξ] (fun y=>canonicalWeightedReducedField hΩ hb hg y (α y) (β y) i) ∧
        fderiv ℝ F ξ=fderiv ℝ
          (fun y=>canonicalWeightedReducedField hΩ hb hg y (α y) (β y) i) ξ := by
  obtain ⟨P,B,b,hP,hB,hb',h⟩ :=
    uniform_actual_exact_coefficient_regular_bounds hΩ hb hg hJ hk₀ hk hK hsub
  refine ⟨P,B,b,hP,hB,hb',?_⟩
  intro p κ hpP hκ hp hq z ξ hξ hnear α β i F
  have hcoeff j := h p κ hpP hκ hp hq z ξ hξ hnear j
  have ha : ContDiffAt ℝ 1 α ξ := contDiffAt_pi.mpr (fun j=>(hcoeff j).1)
  have hb'' : ContDiffAt ℝ 1 β ξ := contDiffAt_pi.mpr (fun j=>(hcoeff j).2.1)
  have hαi : α ξ i≠0 := ne_of_gt (hb'.trans_le (hcoeff i).2.2.1)
  have hβi : β ξ i≠0 := ne_of_gt (hb'.trans_le (hcoeff i).2.2.2.1)
  obtain ⟨hc,he,hd⟩ := canonical_weighted_normalized_circle_contDiffAt hΩ hb hg hholder hα₀ hα₀1 hρ
    ha hb'' (hinside ξ hξ) (hsep ξ hξ) i hαi hβi
  exact ⟨(hcoeff i).2.2.1,(hcoeff i).2.2.2.1,(hcoeff i).2.2.2.2,hc,he.eq_of_nhds,he,hd⟩

end PlanarArxiv.Construction
