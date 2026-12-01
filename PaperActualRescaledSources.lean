import PaperActualRescaledPotential
import LinearRescaledRightHandSide
import PaperActualKernelRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
open scoped NNReal
noncomputable section
open Set RadialShooting
open scoped BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse RadialPower.ProjectedLinear
open PlanarPDE.NormalizedBoundary
open Residual Matching ProjectionCell MatchingGreen Geometric ProjectionWeak
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- All actual projected coefficients and the literal common multiplier are
instantiated. Constants precede every concentration, shift, configuration,
unknown, source and multiplier coefficient. -/
theorem uniform_actual_rescaled_sources {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,BoundaryGeometry.HolderGeometry.C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {k₀ k₁ m l u ρ E Cg Cr : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m)
    (hρ : 0 < ρ) (hE : 0 ≤ E) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hinside : ∀ ξ∈K, ∀ i, Metric.ball (ξ i) (4*ρ)⊆Ω)
    {σ B : ℝ} (hσ : 0≤2+σ) (hσ2 : σ≤2)
    {χ : ℝ→ℝ} (hχ : ∀r, |χ r|≤B) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → 2 < p ∧ 2 < κ*p ∧
      ∀ hp : 1 < p, ∀ hq : 1 < κ*p, ∀ ξ∈K, ∀ z : Fin n → ℝ×ℝ,
      (∀ j, |(z j).1| ≤ E ∧ |(z j).2| ≤ E) → ∀ RU RV : Fin n → Plane → ℝ,
      (∀ j,
        IsH01Poisson Ω (fun x => (max (matchedCellV p κ hp hq ξ z j x) 0)^p)
          (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j) ∧
        IsH01Poisson Ω (fun x => (max (matchedCellU p κ hp hq ξ z j x) 0)^(κ*p))
          (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j) ∧
        ContDiffOn ℝ 2 (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j) (closure Ω) ∧
        ContDiffOn ℝ 2 (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j) (closure Ω) ∧
        EqOn (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j) (fun _ => 0) (frontier Ω) ∧
        EqOn (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j) (fun _ => 0) (frontier Ω)) →
      matchingSystem p κ (canonicalRobin hΩ hΩb hgraph)
        (fun x y => canonicalGreen hΩ hΩb hgraph (x,y)) ξ z = 0 →
      let ε := Real.exp (-(p*concentrationRate κ))
      (∀ i x, x ∈ Metric.ball (ξ i) (3*ρ) →
        |actualErrorU hΩ hΩb hgraph p κ ξ z i x|+
          |actualErrorV hΩ hΩb hgraph p κ ξ z i x| ≤ Cg*‖x-ξ i‖) →
      (∀ i x, x ∈ Metric.ball (ξ i) (3*ρ) →
        |localRemainderU hΩ hΩb hgraph p κ hp hq ξ z RU i x|+
          |localRemainderV hΩ hΩb hgraph p κ hp hq ξ z RV i x| ≤ Cr*ε^(m-2)/p) →
      ∀f g : Plane→ℝ, ContinuousOn f (closure Ω) → ContinuousOn g (closure Ω) →
      ∀u₀ v₀ : Plane→ℝ, ∀M : ℝ, 0≤M → (∀x∈Ω, |u₀ x|+|v₀ x|≤M) →
      ∀c : Fin n×Fin 2→ℝ,
      let δ := fun j => Real.exp (-(p*concentrationRate κ+(z j).1))
      let H := starGauge Ω (residualWeight σ δ ξ) f+starGauge Ω (residualWeight σ δ ξ) g
      ∀i : Fin n, ∀x∈Ω,
        (δ i)^2*(|projectedPotentialU hΩ hΩb hgraph p κ hp hq ξ z RV x*v₀ x+
            (f x+matchedMultiplierSource χ p κ ξ z c x)|+
          |projectedPotentialV hΩ hΩb hgraph p κ hp hq ξ z RU x*u₀ x+
            (g x+matchedMultiplierSource χ p κ ξ z c x)|) ≤ C*(M+H+∑j,|c j|) := by
  obtain ⟨P,CP,hP,hCP,hpot⟩ := uniform_actual_rescaled_potential (n:=n)
    hΩ hΩb hgraph hholder hα hα1 hJ hk₀ hk hm hρ hE hCg hCr hK hinside
  obtain ⟨C,hC,hrhs⟩ := rescaled_linear_rhs_bound (n:=n) hΩb hCP.le hσ hσ2 hχ
  refine ⟨P,C,hP,hC,?_⟩
  intro p κ hpP hκ
  obtain ⟨hp2,hq2,hpot⟩ := hpot p κ hpP hκ
  refine ⟨hp2,hq2,?_⟩
  intro hp hq ξ hξ z hz RU RV hspec hmatch
  dsimp only
  intro herr hrem f g hf hg u₀ v₀ M hM huv c
  have hnon : ∀x∈Ω,
      0≤projectedPotentialU hΩ hΩb hgraph p κ hp hq ξ z RV x ∧
      0≤projectedPotentialV hΩ hΩb hgraph p κ hp hq ξ z RU x := by
    intro x hx
    obtain ⟨hu,hv,_,_⟩ := actual_projected_sums_nonnegative
      hΩ hΩb hgraph p κ hp hq ξ z RU RV hspec x (subset_closure hx)
    exact ⟨mul_nonneg (by linarith) (Real.rpow_nonneg hv _),
      mul_nonneg (by linarith) (Real.rpow_nonneg hu _)⟩
  exact hrhs p κ (by linarith) (hk₀.trans_le hκ.1) (fun j => (z j).1)
    (fun j => (hz j).1) ξ
    (projectedPotentialU hΩ hΩb hgraph p κ hp hq ξ z RV)
    (projectedPotentialV hΩ hΩb hgraph p κ hp hq ξ z RU) u₀ v₀ f g c hf hg hnon
    (hpot hp hq ξ hξ z hz RU RV hspec hmatch herr hrem) M hM huv

end PlanarArxiv.Construction
