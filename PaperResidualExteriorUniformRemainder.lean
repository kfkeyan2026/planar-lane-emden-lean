import PaperResidualExteriorRemainder

/-! Original R56 proof ported to actual C2 Perron construction data.
The inherited R56 authorship and source license are retained. Analytic geometry
upgrades are explicit, and no C4 boundary premise is retained. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open scoped NNReal
open Set Metric MeasureTheory
open scoped BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Residual
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry
open Matching Geometric ProjectionCell MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- An actual globally measurable, compactly supported exterior potential
remainder. Its true topological support is disjoint from every closed smaller
core, and its explicit uniform bound is epsilon^M exp(-p) for every fixed M.
All constants and cutoffs precede every physical and configuration parameter. -/
theorem uniform_actual_exterior_remainder {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {k₀ k₁ m l u ρ E M : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀)
    (hk : k₀≤k₁) (hm : 2 < m) (hρ : 0<ρ) (hE : 0≤E) (hM : 0≤M)
    {K : Set (Fin n→Plane)} (hK : IsCompact K)
    (hinside : ∀ ξ∈K, ∀ i, ball (ξ i) (4*ρ)⊆Ω) :
    ∃ P : ℝ, 0<P ∧ ∀ p κ : ℝ, P≤p → κ∈Icc k₀ k₁ →
      2<p ∧ 2<κ*p ∧ ∀ hp : 1<p, ∀ hq : 1<κ*p,
      ∀ ξ∈K, ∀ z : Fin n→ℝ×ℝ, ∀ RU RV : Fin n→Plane→ℝ,
      (∀ i, |(z i).1|≤E ∧ |(z i).2|≤E) →
      (∀ i,
        IsH01Poisson Ω (fun x=>(max (matchedCellV p κ hp hq ξ z i x) 0)^p)
          (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) ∧
        IsH01Poisson Ω (fun x=>(max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p))
          (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) ∧
        ContDiffOn ℝ 2 (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) (closure Ω) ∧
        ContDiffOn ℝ 2 (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) (closure Ω) ∧
        EqOn (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) (fun _=>0) (frontier Ω) ∧
        EqOn (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) (fun _=>0) (frontier Ω)) →
      let R := projectedExteriorRemainder hΩ hΩb hgraph p κ ρ hp hq ξ z RU RV
      Measurable R ∧ HasCompactSupport R ∧
        (∀ i, Disjoint (tsupport R) (closedBall (ξ i) (ρ/2))) ∧
        ∀ x : Plane, 0≤R x ∧
          R x≤(Real.exp (-(p*concentrationRate κ)))^M*Real.exp (-p) ∧
          R x≤(Real.exp (-(p*concentrationRate κ)))^M/p := by
  obtain ⟨P,hP,hb⟩ := uniform_actual_exterior_powers_potentials
    hΩ hΩb hgraph hholder hα hα1 hJ hk₀ hk hm hρ hE hM hK hinside
  refine ⟨P,hP,?_⟩
  intro p κ hp hκ
  have hh := hb p κ hp hκ
  refine ⟨hh.1,hh.2.1,?_⟩
  intro hpp hqp ξ hξ z RU RV hz hspec
  dsimp only
  have hs := projectedExteriorRemainder_tsupport_subset hΩ hΩb hgraph p κ ρ hpp hqp ξ z RU RV
  refine ⟨projectedExteriorRemainder_measurable hΩ hΩb hgraph p κ ρ hpp hqp ξ z RU RV
    (fun i=>(hspec i).2.2.1) (fun i=>(hspec i).2.2.2.1),
    hΩb.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) (fun x hx=>(hs hx).1),
    projectedExteriorRemainder_smaller_core_disjoint hΩ hΩb hgraph p κ hρ hpp hqp ξ z RU RV,?_⟩
  intro x
  classical
  by_cases hx : x∈closure Ω ∧ ∀ i, ρ≤‖x-ξ i‖
  · rw [projectedExteriorRemainder,if_pos hx]
    obtain ⟨hA,hB,_hpow,hpot⟩ := hh.2.2 hpp hqp ξ hξ z RU RV hz hspec x hx.1 hx.2
    exact ⟨add_nonneg hA hB,hpot,
      hpot.trans (epsilon_exp_remainder_le_inverse_p (by linarith) κ M)⟩
  · rw [projectedExteriorRemainder,if_neg hx]
    exact ⟨le_rfl,by positivity,by positivity⟩

end PlanarArxiv.Construction
