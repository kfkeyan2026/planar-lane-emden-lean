import SignedGreenSmoothApproximation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ContDiff

namespace RadialPower.SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

def smoothingIncrement (N : E → ℝ) (ε : ℝ) : E → ℝ :=
  mollified N ε - mollified N (ε/2)

theorem smoothingIncrement_contDiff {N : E → ℝ} (hN : Continuous N)
    {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (smoothingIncrement N ε) :=
  (mollified_contDiff hN hε).sub (mollified_contDiff hN (half_pos hε))

theorem smoothingIncrement_value {N : E → ℝ} (hN : ContDiff ℝ 1 N)
    {R ε H α : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hH : 0 ≤ H) (hα : 0 ≤ α)
    (hh : ∀ y ∈ closedBall (0 : E) (R+1), ∀ z ∈ closedBall (0 : E) (R+1),
      ‖fderiv ℝ N y-fderiv ℝ N z‖ ≤ H*‖y-z‖^α)
    {x : E} (hx : ‖x‖ ≤ R) : |smoothingIncrement N ε x| ≤ 2*H*ε^α*ε := by
  have ha := (mollified_C1_error hN hε hε1 hH hα hh hx).1
  have hb := (mollified_C1_error hN (half_pos hε) (by linarith : ε/2 ≤ 1) hH hα hh hx).1
  have hr := Real.rpow_le_rpow (half_pos hε).le (by linarith : ε/2 ≤ ε) hα
  have hb' : |mollified N (ε/2) x-N x| ≤ H*ε^α*ε := by
    refine hb.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hr hH) (by linarith)
      (half_pos hε).le (mul_nonneg hH (Real.rpow_nonneg hε.le _))
  have he : smoothingIncrement N ε x = (mollified N ε x-N x)-(mollified N (ε/2) x-N x) := by
    simp only [smoothingIncrement,Pi.sub_apply]
    ring
  rw [he]
  have ht := abs_sub (mollified N ε x-N x) (mollified N (ε/2) x-N x)
  nlinarith

/-- The dyadic difference is genuinely globally smooth, small in value,
and has the quantitative spatial jets required for harmonic interpolation. -/
theorem smoothingIncrement_four_jets :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : E → ℝ), ContDiff ℝ 1 N →
      ∀ R ε B H α : ℝ, 0 < ε → ε ≤ 1 → 0 ≤ B → 0 ≤ H → 0 ≤ α → α ≤ 1 →
      (∀ y, |N y| ≤ B) →
      (∀ y ∈ closedBall (0 : E) (R+1), ∀ z ∈ closedBall (0 : E) (R+1),
        ‖fderiv ℝ N y-fderiv ℝ N z‖ ≤ H*‖y-z‖^α) →
      ∀ x : E, ‖x‖ ≤ R → ∀ j : ℕ, j ≤ 4 →
      ‖iteratedFDeriv ℝ j (smoothingIncrement N ε) x‖ ≤ C*(B+H)*ε^α*ε⁻¹^3 := by
  obtain ⟨C,hC,hCb⟩ := mollified_four_jets
  refine ⟨9*C,by positivity,fun N hN R ε B H α hε hε1 hB hH hα hα1 hNb hh x hx j hj => ?_⟩
  have ha := hCb N hN R ε B H α hε hε1 hB hH hα hα1 hNb hh x hx j hj
  have hb := hCb N hN R (ε/2) B H α (half_pos hε) (by linarith) hB hH hα hα1 hNb hh x hx j hj
  have he : (ε/2)⁻¹^3 = 8*ε⁻¹^3 := by rw [inv_div]; ring
  rw [he] at hb
  have hr := Real.rpow_le_rpow (half_pos hε).le (by linarith : ε/2 ≤ ε) hα
  have hb' : ‖iteratedFDeriv ℝ j (mollified N (ε/2)) x‖ ≤ C*(B+H)*ε^α*(8*ε⁻¹^3) :=
    hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr (mul_nonneg hC.le (add_nonneg hB hH))) (by positivity))
  have hAj : ContDiff ℝ j (mollified N ε) := (mollified_contDiff hN.continuous hε).of_le
    (by exact WithTop.coe_le_coe.mpr le_top)
  have hBj : ContDiff ℝ j (mollified N (ε/2)) := (mollified_contDiff hN.continuous (half_pos hε)).of_le
    (by exact WithTop.coe_le_coe.mpr le_top)
  rw [smoothingIncrement,iteratedFDeriv_sub hAj hBj,Pi.sub_apply]
  have ht := norm_sub_le (iteratedFDeriv ℝ j (mollified N ε) x)
    (iteratedFDeriv ℝ j (mollified N (ε/2)) x)
  nlinarith

end RadialPower.SignedGreen
