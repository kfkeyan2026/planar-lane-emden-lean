import CorrectionBackgroundRadiusIdentity
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperTransportActualMatching
import PaperNonlinearClosedBackground
import SignedGreenPoissonAddition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set
open scoped Topology BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint SignedGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Changing the bookkeeping radius or compact configuration set does not
change the original projected functions when the actual physical matching
data agree. Equality follows from genuine Dirichlet uniqueness. -/
theorem actual_background_closed_identity {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ₁ H₁ Cg₁ Cr₁ m₁ ρ₂ H₂ Cg₂ Cr₂ m₂ : ℝ}
    {K₁ K₂ : Set (Fin N → E)}
    (d₁ : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ₁ H₁ Cg₁ Cr₁ m₁ K₁)
    (d₂ : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ₂ H₂ Cg₂ Cr₂ m₂ K₂)
    (hp : d₁.p=d₂.p) (hκ : d₁.κ=d₂.κ) (hξ : d₁.ξ=d₂.ξ) (hz : d₁.z=d₂.z) :
    EqOn d₁.sumU d₂.sumU (closure Ω) ∧ EqOn d₁.sumV d₂.sumV (closure Ω) ∧
      d₁.closedU=d₂.closedU ∧ d₁.closedV=d₂.closedV := by
  have hU (j : Fin N) : EqOn
      (matchedProjectionU hΩ hb hgraph d₁.p d₁.κ d₁.hp d₁.hq d₁.ξ d₁.z d₁.RU j)
      (matchedProjectionU hΩ hb hgraph d₂.p d₂.κ d₂.hp d₂.hq d₂.ξ d₂.z d₂.RU j) (closure Ω) := by
    apply continuous_dirichlet_representatives_unique hΩ hb (d₁.hspec j).1
      (show IsH01Poisson Ω _ _ from ?_) (d₁.hspec j).2.2.1.continuousOn (d₂.hspec j).2.2.1.continuousOn
    simpa only [hp,hκ,hξ,hz] using (d₂.hspec j).1
  have hV (j : Fin N) : EqOn
      (matchedProjectionV hΩ hb hgraph d₁.p d₁.κ d₁.hp d₁.hq d₁.ξ d₁.z d₁.RV j)
      (matchedProjectionV hΩ hb hgraph d₂.p d₂.κ d₂.hp d₂.hq d₂.ξ d₂.z d₂.RV j) (closure Ω) := by
    apply continuous_dirichlet_representatives_unique hΩ hb (d₁.hspec j).2.1
      (show IsH01Poisson Ω _ _ from ?_) (d₁.hspec j).2.2.2.1.continuousOn (d₂.hspec j).2.2.2.1.continuousOn
    simpa only [hp,hκ,hξ,hz] using (d₂.hspec j).2.1
  have hu : EqOn d₁.sumU d₂.sumU (closure Ω) := fun x hx =>
    Finset.sum_congr rfl (fun j _ => hU j hx)
  have hv : EqOn d₁.sumV d₂.sumV (closure Ω) := fun x hx =>
    Finset.sum_congr rfl (fun j _ => hV j hx)
  exact ⟨hu,hv,BoundedContinuousFunction.ext (fun x => hu x.property),
    BoundedContinuousFunction.ext (fun x => hv x.property)⟩

/-- Two actual backgrounds in the same canonical tube, even with different
geometric radii and compact sets, have exactly the same matching root and
the same projected pair on the closed domain. -/
theorem canonical_background_radius_identity {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations N Ω) :
    ∃ P : ℝ, 0 < P ∧
    ∀ (ρ₁ H₁ Cg₁ Cr₁ m₁ ρ₂ H₂ Cg₂ Cr₂ m₂ : ℝ) (K₁ K₂ : Set (Fin N → E)),
    ∀ d₁ : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ₁ H₁ Cg₁ Cr₁ m₁ K₁,
    ∀ d₂ : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ₂ H₂ Cg₂ Cr₂ m₂ K₂,
    P ≤ d₁.p → d₁.ξ ∈ K → d₁.p=d₂.p → d₁.κ=d₂.κ → d₁.ξ=d₂.ξ →
    ‖d₁.z-leadingConfiguration d₁.κ (canonicalRobin hΩ hb hgraph)
      (fun x y => canonicalGreen hΩ hb hgraph (x,y)) d₁.ξ‖ ≤ 1 →
    ‖d₂.z-leadingConfiguration d₂.κ (canonicalRobin hΩ hb hgraph)
      (fun x y => canonicalGreen hΩ hb hgraph (x,y)) d₂.ξ‖ ≤ 1 →
    d₁.z=d₂.z ∧ EqOn d₁.sumU d₂.sumU (closure Ω) ∧ EqOn d₁.sumV d₂.sumV (closure Ω) ∧
      d₁.closedU=d₂.closedU ∧ d₁.closedV=d₂.closedV := by
  obtain ⟨U,P,C,_hU,hKU,_hUc,hP,_hC,hbranch⟩ :=
    actual_differentiated_matching hΩ hb hgraph hk₀ hk hK hsub
  refine ⟨P,hP,?_⟩
  intro ρ₁ H₁ Cg₁ Cr₁ m₁ ρ₂ H₂ Cg₂ Cr₂ m₂ K₁ K₂ d₁ d₂ hpP hξK hp hκ hξ ht₁ ht₂
  obtain ⟨_hp,_hq,z,_hz,hzspec,_hbound⟩ := hbranch d₁.p d₁.κ hpP d₁.hκ
  have h₁ := (hzspec d₁.ξ (hKU hξK)).2.2.2 d₁.z ht₁ d₁.hmatch
  have h₂ := (hzspec d₁.ξ (hKU hξK)).2.2.2 d₂.z
    (by simpa only [hκ,hξ] using ht₂)
    (by simpa only [hp,hκ,hξ] using d₂.hmatch)
  have hez : d₁.z=d₂.z := h₁.trans h₂.symm
  exact ⟨hez,actual_background_closed_identity d₁ d₂ hp hκ hξ hez⟩

end PlanarArxiv.Construction
