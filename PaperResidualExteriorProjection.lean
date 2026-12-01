import ResidualProjectionUnique
import PaperGeometricClassicalProjectionSupply
import ProjectionParameterShift
import PaperConstructionMatchedCells

/-! Original R56 proof ported to actual C2 Perron construction data.
The inherited R56 authorship and source license are retained. Analytic geometry
upgrades are explicit, and no C4 boundary premise is retained. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open scoped NNReal
open Set Metric RadialShooting
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Residual
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry
open Matching Geometric ProjectionCell MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The true outer Green approximation holds for any input classical
representatives of the matched Poisson projections, including the very same
representatives used in the local expansion. Genuine weak uniqueness is used
to identify them pointwise on the original closure. -/
theorem uniform_same_projection_outer_estimate {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {k₀ k₁ m l u ρ E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀)
    (hk : k₀≤k₁) (hm : 2 < m) (hρ : 0<ρ) (hE : 0≤E) :
    ∃ P D : ℝ, 0<P ∧ 0<D ∧ ∀ p κ : ℝ, P≤p → κ∈Icc k₀ k₁ →
      2<p ∧ 2<κ*p ∧ ∀ hp : 1<p, ∀ hq : 1<κ*p,
      ∀ ξ : Fin n→Plane, ∀ z : Fin n→ℝ×ℝ, ∀ RU RV : Fin n→Plane→ℝ,
      (∀ i, |(z i).1|≤E ∧ |(z i).2|≤E) →
      (∀ i, ball (ξ i) (4*ρ)⊆Ω) →
      (∀ i,
        IsH01Poisson Ω (fun x=>(max (matchedCellV p κ hp hq ξ z i x) 0)^p)
          (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) ∧
        IsH01Poisson Ω (fun x=>(max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p))
          (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) ∧
        ContDiffOn ℝ 2 (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) (closure Ω) ∧
        ContDiffOn ℝ 2 (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) (closure Ω)) →
      ∀ i x, x∈closure Ω → ρ≤‖x-ξ i‖ →
        |matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i x-
          (2*Real.pi*amplitudeU p (κ*p) (p*concentrationRate κ+(z i).1)*
            massA (matchedProfile p κ (z i).2 hp hq)/(κ*p))*canonicalGreen hΩ hΩb hgraph (x,ξ i)| +
        |matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i x-
          (2*Real.pi*amplitudeV p (κ*p) (p*concentrationRate κ+(z i).1)*
            massB (matchedProfile p κ (z i).2 hp hq)/p)*canonicalGreen hΩ hΩb hgraph (x,ξ i)| ≤
          D*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨P₁,C,D,hP₁,_,hD,hsupply⟩ := uniform_classical_projection_value_supply
    hΩ hΩb hgraph hholder hα hα1 hJ hk₀ hk hm (show 0<4*ρ by positivity) hρ hE
  obtain ⟨P₂,hP₂,hshift⟩ := hJ.uniform_shift hk₀ hk hE
  refine ⟨max P₁ P₂,D,hP₁.trans_le (le_max_left _ _),hD,?_⟩
  intro p κ hp hκ
  have hp₁ : P₁≤p := (le_max_left _ _).trans hp
  have hp₂ : P₂≤p := (le_max_right _ _).trans hp
  have hs₀ : massRatioParameter globalSolution κ∈Icc l u :=
    ⟨(hJ.contains κ hκ).1.le,(hJ.contains κ hκ).2.le⟩
  have hbase := hsupply p κ _ 0 hp₁ hκ hs₀ (by simpa using hE)
  refine ⟨hbase.1,hbase.2.1,?_⟩
  intro hpp hqp ξ z RU RV hz hball hspec i x hx hd
  obtain ⟨RUi,RVi,hUi,hVi,hUiC,hViC,_,_,_,hout⟩ :=
    (hsupply p κ _ (z i).1 hp₁ hκ
      (hshift p κ (z i).2 hp₂ hκ (hz i).2) (hz i).1).2.2
      (matchedProfile p κ (z i).2 hpp hqp) (ξ i) (hball i)
  have heU := classical_poisson_unique_on_closure hΩ hΩb
    (hspec i).1 hUi (hspec i).2.2.1.continuousOn hUiC.continuousOn
  have heV := classical_poisson_unique_on_closure hΩ hΩb
    (hspec i).2.1 hVi (hspec i).2.2.2.continuousOn hViC.continuousOn
  have hh := hout x hx hd
  rw [← heU hx,← heV hx] at hh
  exact hh

end PlanarArxiv.Construction
