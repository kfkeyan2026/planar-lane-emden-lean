import ResidualProjectionIdentity
import PaperResidualProjectionSumPDE

/-! Original R56 proof ported to actual C2 Perron construction data.
The inherited R56 authorship and source license are retained. Analytic geometry
upgrades are explicit, and no C4 boundary premise is retained. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Residual
open PlanarPDE.NormalizedBoundary
open ProjectionWeak Geometric ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The manuscript's first residual uses the actual spatial Laplacian of the
actual projected sum and the ordinary real power of the other sum. -/
def projectedResidualU {n : ℕ} {Ω : Set V}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n → V) (z : Fin n → ℝ×ℝ) (RU RV : Fin n → V → ℝ) (x : V) : ℝ :=
  -Laplacian.laplacian (fun y => ∑ i,matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i y) x-
    (∑ i,matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i x)^p

def projectedResidualV {n : ℕ} {Ω : Set V}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n → V) (z : Fin n → ℝ×ℝ) (RU RV : Fin n → V → ℝ) (x : V) : ℝ :=
  -Laplacian.laplacian (fun y => ∑ i,matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i y) x-
    (∑ i,matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i x)^(κ*p)

/-- The exact residual identity is derived from the real finite-sum
Laplacian equation. Its last clause separates any chosen cell from all other
actual positive-part cell sources. -/
theorem projected_residual_source_identity {n : ℕ} {Ω : Set V}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n → V) (z : Fin n → ℝ×ℝ) (RU RV : Fin n → V → ℝ)
    (hspec : ∀ i,
      IsH01Poisson Ω (fun x => (max (matchedCellV p κ hp hq ξ z i x) 0)^p)
        (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) ∧
      IsH01Poisson Ω (fun x => (max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p))
        (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) ∧
      ContDiffOn ℝ 2 (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) (closure Ω) ∧
      ContDiffOn ℝ 2 (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) (closure Ω)) :
    ∀ x ∈ Ω,
      projectedResidualU hΩ hΩb hgraph p κ hp hq ξ z RU RV x=
        (∑ j,(max (matchedCellV p κ hp hq ξ z j x) 0)^p)-
          (∑ j,matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j x)^p ∧
      projectedResidualV hΩ hΩb hgraph p κ hp hq ξ z RU RV x=
        (∑ j,(max (matchedCellU p κ hp hq ξ z j x) 0)^(κ*p))-
          (∑ j,matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j x)^(κ*p) ∧
      ∀ i : Fin n,
        projectedResidualU hΩ hΩb hgraph p κ hp hq ξ z RU RV x=
          ((max (matchedCellV p κ hp hq ξ z i x) 0)^p-
            (∑ j,matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j x)^p)+
            ∑ j ∈ Finset.univ.erase i,(max (matchedCellV p κ hp hq ξ z j x) 0)^p ∧
        projectedResidualV hΩ hΩb hgraph p κ hp hq ξ z RU RV x=
          ((max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p)-
            (∑ j,matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j x)^(κ*p))+
            ∑ j ∈ Finset.univ.erase i,(max (matchedCellU p κ hp hq ξ z j x) 0)^(κ*p) := by
  intro x hx
  obtain ⟨hU,hV⟩ := actual_projected_sum_equations hΩ hΩb hgraph p κ hp hq ξ z RU RV hspec x hx
  have hRU : projectedResidualU hΩ hΩb hgraph p κ hp hq ξ z RU RV x=
      (∑ j,(max (matchedCellV p κ hp hq ξ z j x) 0)^p)-
        (∑ j,matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j x)^p := by
    unfold projectedResidualU
    rw [hU]
  have hRV : projectedResidualV hΩ hΩb hgraph p κ hp hq ξ z RU RV x=
      (∑ j,(max (matchedCellU p κ hp hq ξ z j x) 0)^(κ*p))-
        (∑ j,matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j x)^(κ*p) := by
    unfold projectedResidualV
    rw [hV]
  refine ⟨hRU,hRV,?_⟩
  intro i
  exact ⟨hRU.trans (finite_source_difference_split _ _ i),hRV.trans (finite_source_difference_split _ _ i)⟩

end PlanarArxiv.Construction
