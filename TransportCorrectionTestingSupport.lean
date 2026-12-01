import TransportCorrectionMultiplierPlateau
import LinearTestingWeightSmooth

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.TransportCorrection
open ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_testing_tsupport {χ : ℝ → ℝ} {ρ : ℝ}
    (hcut : ∀r,2*ρ ≤ r → χ r=0) (δ : ℝ) (ξ : E) (k : Fin 2) :
    tsupport (translationTestingWeight χ δ ξ k) ⊆ closedBall ξ (2*ρ) := by
  apply closure_minimal ?_ isClosed_closedBall
  intro x hx
  by_contra hn
  have hd : 2*ρ ≤ ‖x-ξ‖ := by
    have hh : 2*ρ < ‖x-ξ‖ := by simpa only [mem_closedBall,dist_eq_norm,not_le] using hn
    exact hh.le
  exact hx (by simp only [translationTestingWeight,hcut _ hd,zero_mul])

theorem actual_testing_compact_inside {N : ℕ} {Ω : Set E} {ρ : ℝ}
    (hρ : 0 < ρ) (ξ : Fin N → E)
    (hinside : ∀j,ball (ξ j) (4*ρ) ⊆ Ω) {χ : ℝ → ℝ}
    (hcut : ∀r,2*ρ ≤ r → χ r=0) (δ : Fin N → ℝ) (j : Fin N) (k : Fin 2) :
    HasCompactSupport (translationTestingWeight χ (δ j) (ξ j) k) ∧
      tsupport (translationTestingWeight χ (δ j) (ξ j) k) ⊆ Ω := by
  have hs := actual_testing_tsupport hcut (δ j) (ξ j) k
  refine ⟨(isCompact_closedBall (ξ j) (2*ρ)).of_isClosed_subset (isClosed_tsupport _) hs,?_⟩
  intro x hx
  apply hinside j
  have hd : ‖x-ξ j‖ ≤ 2*ρ := by simpa only [mem_closedBall,dist_eq_norm] using hs hx
  rw [mem_ball,dist_eq_norm]
  linarith

end RadialPower.TransportCorrection
