import PaperNonlinearComplete
import PaperNonlinearBoundedComplete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.Residual RadialPower.LinearInverse
open RadialPower.ProjectionCell RadialPower.Geometric RadialPower.Matching
open scoped BigOperators NNReal
namespace PlanarArxiv.Construction
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Lemma 4.6 on the original C2alpha domain: the actual constructed
projection background satisfies both the quadratic and Lipschitz nonlinear
remainder estimates, uniformly on every allowed C0/p perturbation ball. -/
theorem lemma_4_6 {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0 < α) (hα1 : α < 1)
    {k₀ k₁ m l u ρ σ C₀:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2 < m) (hσm:2+σ ≤ m)
    (hC₀:0 < C₀) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N Ω) (hρ:0 < ρ)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    let hgraph := fun x hx => (hholder x hx).to_C2
    ∃(U:Set (Fin N→E)) (P C:ℝ),IsOpen U ∧ K⊆U ∧ 0 < P ∧ 0 < C ∧
      ∀p κ:ℝ,P ≤ p→κ∈Icc k₀ k₁→2 < p ∧ 2 < κ*p ∧
      ∀hp:1 < p,∀hq:1 < κ*p,
      ∃z:(Fin N→E)→Fin N→ℝ×ℝ,ContDiffOn ℝ 1 z U ∧
        (∀ξ∈U,matchingSystem p κ (canonicalRobin hΩ hb hgraph)
          (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) ξ (z ξ)=0 ∧
          ‖z ξ-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
            (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) ξ‖ < 1) ∧
        ∀ξ∈K,∃RU RV:Fin N→E→ℝ,
          ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ (z ξ) RU RV ∧
          (∀x∈closure Ω,0 ≤ ∑j,matchedProjectionV hΩ hb hgraph p κ hp hq ξ (z ξ) RV j x) ∧
          (∀x∈closure Ω,0 ≤ ∑j,matchedProjectionU hΩ hb hgraph p κ hp hq ξ (z ξ) RU j x) ∧
          NonlinearRemainderEstimates Ω
            (residualWeight σ (fun j=>Real.exp (-(p*concentrationRate κ+(z ξ j).1))) ξ)
            (fun x=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq ξ (z ξ) RV j x)
            (fun x=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq ξ (z ξ) RU j x)
            p (κ*p) C C₀ := by
  dsimp only
  exact actual_full_nonlinear_remainder hΩ hb (fun x hx => (hholder x hx).to_C2)
    hholder hα hα1 hJ hk₀ hk hm hσm hC₀ hK hsub hρ hinside hsep

/-- The same literal bounds for arbitrary bounded perturbations; continuity is not required. -/
theorem lemma_4_6_bounded {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0 < α) (hα1 : α < 1)
    {k₀ k₁ m l u ρ σ C₀:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2 < m) (hσm:2+σ ≤ m)
    (hC₀:0 < C₀) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N Ω) (hρ:0 < ρ)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    let hgraph := fun x hx => (hholder x hx).to_C2
    ∃(U:Set (Fin N→E)) (P C:ℝ),IsOpen U ∧ K⊆U ∧ 0 < P ∧ 0 < C ∧
      ∀p κ:ℝ,P ≤ p→κ∈Icc k₀ k₁→2 < p ∧ 2 < κ*p ∧
      ∀hp:1 < p,∀hq:1 < κ*p,
      ∃z:(Fin N→E)→Fin N→ℝ×ℝ,ContDiffOn ℝ 1 z U ∧
        (∀ξ∈U,matchingSystem p κ (canonicalRobin hΩ hb hgraph)
          (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) ξ (z ξ)=0 ∧
          ‖z ξ-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
            (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) ξ‖ < 1) ∧
        ∀ξ∈K,∃RU RV:Fin N→E→ℝ,
          ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ (z ξ) RU RV ∧
          (∀x∈closure Ω,0 ≤ ∑j,matchedProjectionV hΩ hb hgraph p κ hp hq ξ (z ξ) RV j x) ∧
          (∀x∈closure Ω,0 ≤ ∑j,matchedProjectionU hΩ hb hgraph p κ hp hq ξ (z ξ) RU j x) ∧
          BoundedNonlinearRemainderEstimates Ω
            (residualWeight σ (fun j=>Real.exp (-(p*concentrationRate κ+(z ξ j).1))) ξ)
            (fun x=>∑j,matchedProjectionV hΩ hb hgraph p κ hp hq ξ (z ξ) RV j x)
            (fun x=>∑j,matchedProjectionU hΩ hb hgraph p κ hp hq ξ (z ξ) RU j x)
            p (κ*p) C C₀ := by
  dsimp only
  exact actual_full_bounded_nonlinear_remainder hΩ hb (fun x hx => (hholder x hx).to_C2)
    hholder hα hα1 hJ hk₀ hk hm hσm hC₀ hK hsub hρ hinside hsep

end PlanarArxiv.Construction
