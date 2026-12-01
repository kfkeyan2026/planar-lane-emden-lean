import TransportCorrectionEquationActualResidual
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import TransportCorrectionEquationResidual
import TransportRawSourceBCFC1
import PaperResidualProjectionIdentity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter
open scoped Topology BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open Residual ProjectedLinear ProjectionCell Geometric LinearInverse
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual spatial-Laplacian residual equals raw cell source minus
the other actual projected background power. This is an interior identity,
so no ordinary boundary Laplacian identity is presumed. -/
theorem actual_raw_bcf_residual_identity {n : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1 < p) (hq : 1 < κ*p)
    (ξ : Fin n → E) (z : Fin n → ℝ×ℝ) (RU RV : Fin n → E → ℝ)
    (hspec : ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ z RU RV)
    (SU SV BU BV : closure Ω →ᵇ ℝ)
    (hvalues : ∀x:closure Ω,
      SU x=(∑j,(max (matchedCellV p κ hp hq ξ z j x) 0)^p) ∧
      SV x=(∑j,(max (matchedCellU p κ hp hq ξ z j x) 0)^(κ*p)) ∧
      BU x=(∑j,matchedProjectionU hΩ hb hgraph p κ hp hq ξ z RU j x) ∧
      BV x=(∑j,matchedProjectionV hΩ hb hgraph p κ hp hq ξ z RV j x)) :
    ∀x∈Ω,
      projectedResidualU hΩ hb hgraph p κ hp hq ξ z RU RV x=
        closedDatumExtension SU x-(max (closedDatumExtension BV x) 0)^p ∧
      projectedResidualV hΩ hb hgraph p κ hp hq ξ z RU RV x=
        closedDatumExtension SV x-(max (closedDatumExtension BU x) 0)^(κ*p) := by
  have hres := projected_residual_source_identity hΩ hb hgraph p κ hp hq ξ z RU RV
    (fun j => ⟨(hspec j).1,(hspec j).2.1,(hspec j).2.2.1,(hspec j).2.2.2.1⟩)
  have hn := actual_projected_sums_nonnegative hΩ hb hgraph p κ hp hq ξ z RU RV hspec
  intro x hx
  have hh := hvalues ⟨x,subset_closure hx⟩
  simp only [closedDatumExtension_apply _ x (subset_closure hx),hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,
    max_eq_left (hn x (subset_closure hx)).1,max_eq_left (hn x (subset_closure hx)).2.1]
  exact ⟨(hres x hx).1,(hres x hx).2.1⟩

/-- Genuine BCF derivatives of the original raw sources and backgrounds
produce the ordinary parameter derivatives of the literal Laplacian
residuals. The raw derivatives are then identified with the exact terms
needed when differentiating the correction equation. -/
theorem actual_raw_bcf_residual_parameter_derivative {n : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1 < p) (hq : 1 < κ*p)
    (ξ : ℝ → Fin n → E) (z : ℝ → Fin n → ℝ×ℝ)
    (RU RV : ℝ → Fin n → E → ℝ)
    (hspec : ∀ᶠt in 𝓝 (0:ℝ),ActualProjectionSpec hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) (RV t))
    (SU SV BU BV : ℝ → closure Ω →ᵇ ℝ)
    (DSU DSV DBU DBV : closure Ω →ᵇ ℝ)
    (hSU : HasDerivAt SU DSU 0) (hSV : HasDerivAt SV DSV 0)
    (hBU : HasDerivAt BU DBU 0) (hBV : HasDerivAt BV DBV 0)
    (hvalues : ∀ᶠt in 𝓝 (0:ℝ),∀x:closure Ω,
      SU t x=(∑j,(max (matchedCellV p κ hp hq (ξ t) (z t) j x) 0)^p) ∧
      SV t x=(∑j,(max (matchedCellU p κ hp hq (ξ t) (z t) j x) 0)^(κ*p)) ∧
      BU t x=(∑j,matchedProjectionU hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) j x) ∧
      BV t x=(∑j,matchedProjectionV hΩ hb hgraph p κ hp hq (ξ t) (z t) (RV t) j x)) :
    ∀x∈Ω,
      let R := fun t => projectedResidualU hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) (RV t) x
      let S := fun t => projectedResidualV hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) (RV t) x
      HasDerivAt R (closedDatumExtension DSU x-
        p*(closedDatumExtension (BV 0) x)^(p-1)*closedDatumExtension DBV x) 0 ∧
      HasDerivAt S (closedDatumExtension DSV x-
        (κ*p)*(closedDatumExtension (BU 0) x)^(κ*p-1)*closedDatumExtension DBU x) 0 ∧
      closedDatumExtension DSU x=deriv R 0+
        p*(closedDatumExtension (BV 0) x)^(p-1)*closedDatumExtension DBV x ∧
      closedDatumExtension DSV x=deriv S 0+
        (κ*p)*(closedDatumExtension (BU 0) x)^(κ*p-1)*closedDatumExtension DBU x := by
  have hid := hspec.and hvalues |>.mono (fun t ht =>
    actual_raw_bcf_residual_identity hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) (RV t)
      ht.1 (SU t) (SV t) (BU t) (BV t) ht.2)
  intro x hx R S
  have hv0 := hvalues.self_of_nhds ⟨x,subset_closure hx⟩
  have hn := actual_projected_sums_nonnegative hΩ hb hgraph p κ hp hq
    (ξ 0) (z 0) (RU 0) (RV 0) hspec.self_of_nhds x (subset_closure hx)
  have hBUp : 0 ≤ closedDatumExtension (BU 0) x := by
    rw [closedDatumExtension_apply _ x (subset_closure hx),hv0.2.2.1]
    exact hn.1
  have hBVp : 0 ≤ closedDatumExtension (BV 0) x := by
    rw [closedDatumExtension_apply _ x (subset_closure hx),hv0.2.2.2]
    exact hn.2.1
  have hU := bcf_raw_source_residual_derivative hp SU BV DSU DBV hSU hBV
    (fun t y => projectedResidualU hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) (RV t) y)
    (hid.mono (fun t ht y hy => (ht y hy).1)) hx hBVp
  have hV := bcf_raw_source_residual_derivative hq SV BU DSV DBU hSV hBU
    (fun t y => projectedResidualV hΩ hb hgraph p κ hp hq (ξ t) (z t) (RU t) (RV t) y)
    (hid.mono (fun t ht y hy => (ht y hy).2)) hx hBUp
  exact ⟨hU.1,hV.1,hU.2,hV.2⟩

end PlanarArxiv.Construction
