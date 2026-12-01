import PaperConstructionMatchedCells
import ResidualPotentialContinuous

/-! R56 ResidualPotentialContinuous transplanted to the genuine C2 Perron construction data.
Generic radial cells and finite-sum algebra are reused unchanged; the original
source is retained and its author/license attribution is preserved. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set
open scoped BigOperators
namespace PlanarArxiv.Construction
open RadialPower.Geometric RadialPower.Residual PlanarPDE.NormalizedBoundary
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def projectedPotentialU {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1 < p) (hq : 1 < κ*p)
    (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) (RV : Fin n → Plane → ℝ) (x : Plane) : ℝ :=
  p*(∑ j,matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j x)^(p-1)

def projectedPotentialV {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1 < p) (hq : 1 < κ*p)
    (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) (RU : Fin n → Plane → ℝ) (x : Plane) : ℝ :=
  (κ*p)*(∑ j,matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j x)^(κ*p-1)

def localPotentialDiscrepancy {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1 < p) (hq : 1 < κ*p)
    (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) (RU RV : Fin n → Plane → ℝ)
    (i : Fin n) (x : Plane) : ℝ :=
  |projectedPotentialU hΩ hΩb hgraph p κ hp hq ξ z RV x-p*(max (matchedCellV p κ hp hq ξ z i x) 0)^(p-1)|+
  |projectedPotentialV hΩ hΩb hgraph p κ hp hq ξ z RU x-(κ*p)*(max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p-1)|

/-- The integrand in the original potential discrepancy is genuinely
continuous on the original closure, from the actual classical projections
and actual globally C2 cells. -/
theorem localPotentialDiscrepancy_continuousOn {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1 < p) (hq : 1 < κ*p)
    (ξ : Fin n → Plane) (z : Fin n → ℝ×ℝ) (RU RV : Fin n → Plane → ℝ)
    (hPU : ∀ j, ContDiffOn ℝ 2 (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j) (closure Ω))
    (hPV : ∀ j, ContDiffOn ℝ 2 (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j) (closure Ω))
    (i : Fin n) :
    ContinuousOn (localPotentialDiscrepancy hΩ hΩb hgraph p κ hp hq ξ z RU RV i) (closure Ω) := by
  have hcU : ContinuousOn (fun x => ∑ j,matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU j x) (closure Ω) :=
    continuousOn_finsetSum _ (fun j _ => (hPU j).continuousOn)
  have hcV : ContinuousOn (fun x => ∑ j,matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV j x) (closure Ω) :=
    continuousOn_finsetSum _ (fun j _ => (hPV j).continuousOn)
  obtain ⟨hCellU,hCellV⟩ := matched_cells_contDiff_two p κ hp hq ξ z i
  have hAU : ContinuousOn (projectedPotentialU hΩ hΩb hgraph p κ hp hq ξ z RV) (closure Ω) :=
    (hcV.rpow_const (fun _ _ => Or.inr (by linarith))).const_mul p
  have hBV : ContinuousOn (projectedPotentialV hΩ hΩb hgraph p κ hp hq ξ z RU) (closure Ω) :=
    (hcU.rpow_const (fun _ _ => Or.inr (by linarith))).const_mul (κ*p)
  have hAi : Continuous (fun x => p*(max (matchedCellV p κ hp hq ξ z i x) 0)^(p-1)) :=
    ((hCellV.continuous.max continuous_const).rpow_const (fun _ => Or.inr (by linarith))).const_mul p
  have hBi : Continuous (fun x => (κ*p)*(max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p-1)) :=
    ((hCellU.continuous.max continuous_const).rpow_const (fun _ => Or.inr (by linarith))).const_mul (κ*p)
  exact (hAU.sub hAi.continuousOn).abs.add (hBV.sub hBi.continuousOn).abs

end PlanarArxiv.Construction
