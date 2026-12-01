import ResidualPotentialContinuous
import PositivePowerLogSmooth

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
open scoped Topology ContDiff BigOperators
namespace RadialPower.ProjectedLinear
open Residual Geometric ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem max_rpow_contDiff_one {p : ℝ} (hp : 1<p) :
    ContDiff ℝ 1 (fun t : ℝ => (max t 0)^p) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hh := (PowerParameter.positivePowerLog_contDiffAt 1 0
    (x := (t,p)) (by simpa)).comp t (contDiffAt_id.prodMk contDiffAt_const)
  have he : (fun t : ℝ => PowerParameter.positivePowerLog 0 (t,p)) =
      (fun t : ℝ => (max t 0)^p) := funext (positivePowerLog_zero_eq_max_rpow (by linarith))
  change ContDiffAt ℝ 1 (fun t : ℝ => PowerParameter.positivePowerLog 0 (t,p)) t at hh
  rwa [he] at hh

/-- The actual ordinary-power potentials are C1 on the full closure,
including zeros; positivity is derived from the genuine projected Poisson solutions. -/
theorem actual_projected_potentials_contDiff_one {n : ℕ} {Ω : Set V}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω,C4GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p) (hp2 : 2<p) (hq2 : 2<κ*p)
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
    ContDiffOn ℝ 1 (projectedPotentialU hΩ hΩb hgraph p κ hp hq ξ z RV) (closure Ω) ∧
    ContDiffOn ℝ 1 (projectedPotentialV hΩ hΩb hgraph p κ hp hq ξ z RU) (closure Ω) := by
  have hU : ContDiffOn ℝ 1 (fun x => ∑i,matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ z RU i x) (closure Ω) :=
    ContDiffOn.sum (fun i _ => (hspec i).2.2.1.of_le (by norm_num))
  have hV : ContDiffOn ℝ 1 (fun x => ∑i,matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ z RV i x) (closure Ω) :=
    ContDiffOn.sum (fun i _ => (hspec i).2.2.2.1.of_le (by norm_num))
  have hnon := actual_projected_sums_nonnegative hΩ hΩb hgraph p κ hp hq ξ z RU RV hspec
  have hAu := (contDiffOn_const (c := p)).mul
    ((max_rpow_contDiff_one (p:=p-1) (by linarith)).comp_contDiffOn hV)
  have hBv := (contDiffOn_const (c := κ*p)).mul
    ((max_rpow_contDiff_one (p:=κ*p-1) (by linarith)).comp_contDiffOn hU)
  constructor
  · apply hAu.congr
    intro x hx
    simp only [projectedPotentialU,Function.comp_def,max_eq_left (hnon x hx).2.1]
  · apply hBv.congr
    intro x hx
    simp only [projectedPotentialV,Function.comp_def,max_eq_left (hnon x hx).1]

end RadialPower.ProjectedLinear
