import ResidualProjectionSumPDE
import PaperActualProjectedPotentialC1

/-! Original R56 proof ported to actual C2 Perron construction data.
The inherited R56 authorship and source license are retained. Analytic geometry
upgrades are explicit, and no C4 boundary premise is retained. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Residual
open PlanarPDE.NormalizedBoundary
open ProjectionWeak ProjectionCell Geometric ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Both actual projected sums satisfy the literal finite-power sum Poisson
equations. No equation for the sum is supplied as a hypothesis. -/
theorem actual_projected_sum_equations {n : ℕ} {Ω : Set V}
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
      -Laplacian.laplacian (fun y => ∑ i,matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i y) x=
        ∑ i,(max (matchedCellV p κ hp hq ξ z i x) 0)^p ∧
      -Laplacian.laplacian (fun y => ∑ i,matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i y) x=
        ∑ i,(max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p) := by
  have hfU (i : Fin n) : ContinuousOn (fun y => (max (matchedCellV p κ hp hq ξ z i y) 0)^p) Ω :=
    (((matched_cells_contDiff_two p κ hp hq ξ z i).2.continuous.max continuous_const).rpow_const
      (fun _ => Or.inr (by linarith))).continuousOn
  have hfV (i : Fin n) : ContinuousOn (fun y => (max (matchedCellU p κ hp hq ξ z i y) 0)^(κ*p)) Ω :=
    (((matched_cells_contDiff_two p κ hp hq ξ z i).1.continuous.max continuous_const).rpow_const
      (fun _ => Or.inr (by linarith))).continuousOn
  intro x hx
  exact ⟨classical_weak_poisson_sum hΩ _ _ hfU (fun i => (hspec i).1)
      (fun i => (hspec i).2.2.1) x hx,
    classical_weak_poisson_sum hΩ _ _ hfV (fun i => (hspec i).2.1)
      (fun i => (hspec i).2.2.2) x hx⟩

end PlanarArxiv.Construction
