import ResidualProjectionPositiveBase
import GeometricMatchedIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
namespace RadialPower.Residual
open ProjectionWeak ProjectionCell Geometric ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The finite matched cells have actual global C2 regularity by their
already proved physical cell equations, including the bubble centre. -/
theorem matched_cells_contDiff_two {n : ℕ} (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n → V) (z : Fin n → ℝ×ℝ) (i : Fin n) :
    ContDiff ℝ 2 (matchedCellU p κ hp hq ξ z i) ∧
    ContDiff ℝ 2 (matchedCellV p κ hp hq ξ z i) := by
  obtain ⟨hU,hV,_⟩ := actual_defined_physical_cells (matchedProfile p κ (z i).2 hp hq)
    hp hq (p*concentrationRate κ+(z i).1) (ξ i)
  exact ⟨hU,hV⟩

/-- The same actual projected bubbles produced by the local matched
expansion are nonnegative on the entire original closure. Their forcing
continuity is proved from the real cells, not supplied as a hypothesis. -/
theorem actual_matched_projections_nonnegative {n : ℕ} {Ω : Set V}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n → V) (z : Fin n → ℝ×ℝ) (RU RV : Fin n → V → ℝ)
    (hspec : ∀ i,
      IsH01Poisson Ω (fun x => (max (matchedCellV p κ hp hq ξ z i x) 0)^p)
        (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) ∧
      IsH01Poisson Ω (fun x => (max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p))
        (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) ∧
      ContDiffOn ℝ 2 (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) (closure Ω) ∧
      ContDiffOn ℝ 2 (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) (closure Ω) ∧
      EqOn (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) (fun _ => 0) (frontier Ω) ∧
      EqOn (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) (fun _ => 0) (frontier Ω)) :
    ∀ i x, x ∈ closure Ω →
      0 ≤ matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i x ∧
      0 ≤ matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i x := by
  intro i x hx
  obtain ⟨hU,hV⟩ := matched_cells_contDiff_two p κ hp hq ξ z i
  have hfU : Continuous (fun y => (max (matchedCellV p κ hp hq ξ z i y) 0)^p) :=
    (hV.continuous.max continuous_const).rpow_const (fun _ => Or.inr (by linarith))
  have hfV : Continuous (fun y => (max (matchedCellU p κ hp hq ξ z i y) 0)^(κ*p)) :=
    (hU.continuous.max continuous_const).rpow_const (fun _ => Or.inr (by linarith))
  obtain ⟨hPU,hPV,hPUreg,hPVreg,hPUz,hPVz⟩ := hspec i
  exact ⟨classical_weak_poisson_nonneg hΩ hΩb hfU.continuousOn
      (fun y _ => Real.rpow_nonneg (le_max_right _ _) _) hPU hPUreg hPUz x hx,
    classical_weak_poisson_nonneg hΩ hΩb hfV.continuousOn
      (fun y _ => Real.rpow_nonneg (le_max_right _ _) _) hPV hPVreg hPVz x hx⟩

/-- Genuine pointwise nonnegativity of the actual finite projected sums,
and the exact identification of the manuscript's plain real powers with the
positive-part powers used in the physical Poisson sources. -/
theorem actual_projected_sums_nonnegative {n : ℕ} {Ω : Set V}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n → V) (z : Fin n → ℝ×ℝ) (RU RV : Fin n → V → ℝ)
    (hspec : ∀ i,
      IsH01Poisson Ω (fun x => (max (matchedCellV p κ hp hq ξ z i x) 0)^p)
        (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) ∧
      IsH01Poisson Ω (fun x => (max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p))
        (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) ∧
      ContDiffOn ℝ 2 (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) (closure Ω) ∧
      ContDiffOn ℝ 2 (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) (closure Ω) ∧
      EqOn (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i) (fun _ => 0) (frontier Ω) ∧
      EqOn (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i) (fun _ => 0) (frontier Ω)) :
    ∀ x ∈ closure Ω,
      let U := ∑ i,matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i x
      let W := ∑ i,matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i x
      0 ≤ U ∧ 0 ≤ W ∧ (max W 0)^p=W^p ∧ (max U 0)^(κ*p)=U^(κ*p) := by
  intro x hx
  dsimp only
  have hnon := actual_matched_projections_nonnegative hΩ hΩb hgraph p κ hp hq ξ z RU RV hspec
  have hU : 0 ≤ ∑ i,matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i x :=
    Finset.sum_nonneg (fun i _ => (hnon i x hx).1)
  have hV : 0 ≤ ∑ i,matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i x :=
    Finset.sum_nonneg (fun i _ => (hnon i x hx).2)
  exact ⟨hU,hV,by rw [max_eq_left hV],by rw [max_eq_left hU]⟩

end RadialPower.Residual
