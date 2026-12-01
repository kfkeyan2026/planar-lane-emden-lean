import TransportCorrectionActualSourcePoisson

import PaperNonlinearCorrectionSourceClassical

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.TransportCorrection
namespace PlanarArxiv.Construction
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
  ProjectionBoundaryRegularity NonlinearFixedPoint SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Subtracting the actual projected bubbles from the actual corrected
Poisson equation gives the literal residual/increment source of the same
correction, against every H01 test. -/
theorem actual_nonlinear_correction_source_poisson {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)} {d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K}
    {χ : ℝ → ℝ} {η C : ℝ} (a : ActualNonlinearCorrection d χ η C) :
    let SU := fun x:E => -d.residualU x+
      ((max (d.sumV x+a.ψ x) 0)^d.p-(max (d.sumV x) 0)^d.p)+∑j,a.c j*d.testingWeight χ j x
    let SV := fun x:E => -d.residualV x+
      ((max (d.sumU x+a.φ x) 0)^(d.κ*d.p)-(max (d.sumU x) 0)^(d.κ*d.p))+∑j,a.c j*d.testingWeight χ j x
    IsH01Poisson Ω SU a.φ ∧ IsH01Poisson Ω SV a.ψ := by
  intro SU SV
  have hzero : IsH01Poisson Ω (fun _ : E => (0:ℝ)) (fun _ : E => (0:ℝ)) := by
    simpa only [zero_mul] using isH01Poisson_smul hΩ a.poissonU 0
  have hPU := isH01Poisson_finset_add hΩ Finset.univ
    (fun j x => (max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^d.p)
    (matchedProjectionU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU)
    (fun j => (d.hspec j).1) hzero
  have hPV := isH01Poisson_finset_add hΩ Finset.univ
    (fun j x => (max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^(d.κ*d.p))
    (matchedProjectionV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV)
    (fun j => (d.hspec j).2.1) hzero
  simp only [add_zero] at hPU hPV
  have hU := isH01Poisson_add hΩ a.poissonU (isH01Poisson_smul hΩ hPU (-1))
  have hV := isH01Poisson_add hΩ a.poissonV (isH01Poisson_smul hΩ hPV (-1))
  change IsH01Poisson Ω _ (fun x => (d.sumU x+a.φ x)+(-1)*d.sumU x) at hU
  change IsH01Poisson Ω _ (fun x => (d.sumV x+a.ψ x)+(-1)*d.sumV x) at hV
  have heU : (fun x => (d.sumU x+a.φ x)+(-1)*d.sumU x)=a.φ := by
    funext x
    ring
  have heV : (fun x => (d.sumV x+a.ψ x)+(-1)*d.sumV x)=a.ψ := by
    funext x
    ring
  rw [heU] at hU
  rw [heV] at hV
  have hn := actual_projected_sums_nonnegative hΩ hb hgraph d.p d.κ d.hp d.hq
    d.ξ d.z d.RU d.RV d.hspec
  constructor
  · apply isH01Poisson_source_congr hΩ hU
    intro x hx
    dsimp [SU,ActualLinearBackground.residualU]
    rw [max_eq_left (show 0 ≤ d.sumV x from (hn x (subset_closure hx)).2.1)]
    ring
  · apply isH01Poisson_source_congr hΩ hV
    intro x hx
    dsimp [SV,ActualLinearBackground.residualV]
    rw [max_eq_left (show 0 ≤ d.sumU x from (hn x (subset_closure hx)).1)]
    ring

end PlanarArxiv.Construction
