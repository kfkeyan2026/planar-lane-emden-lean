import SignedGreenSmoothApproximation
import SignedGreenDyadicInterpolation
import SignedGreenApproximationH1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open ProjectionWeak ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem mollified_dyadic_error_tendsto_zero {H α : ℝ} (hα : 0 < α) :
    Tendsto (fun n => H*(delta_n n)^α) atTop (𝓝 0) := by
  have ht : Tendsto delta_n atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using tendsto_const_nhds.mul (ht.rpow_const_nhds_zero hα)

theorem mollified_dyadic_tendsto {N : E → ℝ} (hN : ContDiff ℝ 1 N)
    {R H α : ℝ} (hH : 0 ≤ H) (hα : 0 < α)
    (hh : ∀ y ∈ closedBall (0 : E) (R+1), ∀ z ∈ closedBall (0 : E) (R+1),
      ‖fderiv ℝ N y-fderiv ℝ N z‖ ≤ H*‖y-z‖^α)
    {x : E} (hx : ‖x‖ ≤ R) :
    Tendsto (fun n => mollified N (delta_n n) x) atTop (𝓝 (N x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (mollified_dyadic_error_tendsto_zero (H := H) hα)
  have hb := (mollified_C1_error hN (delta_n_pos n) (delta_n_le_one n) hH hα.le hh hx).1
  simpa only [Real.norm_eq_abs] using hb.trans
    (mul_le_of_le_one_right (mul_nonneg hH (Real.rpow_nonneg (delta_n_pos n).le _)) (delta_n_le_one n))

theorem mollified_dyadic_H1 {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {N : E → ℝ} (hN : ContDiff ℝ 1 N)
    {R H α : ℝ} (hΩR : Ω ⊆ closedBall (0 : E) R) (hH : 0 ≤ H) (hα : 0 < α)
    (hh : ∀ y ∈ closedBall (0 : E) (R+1), ∀ z ∈ closedBall (0 : E) (R+1),
      ‖fderiv ℝ N y-fderiv ℝ N z‖ ≤ H*‖y-z‖^α) :
    Tendsto (fun n => l2Size Ω (fun x => mollified N (delta_n n) x-N x)) atTop (𝓝 0) ∧
      Tendsto (fun n => ‖DeGiorgi.gradLpOfWitness (contDiffWitness hΩ hΩb
        ((mollified_contDiff hN.continuous (delta_n_pos n)).of_le (by norm_cast)))-
        DeGiorgi.gradLpOfWitness (contDiffWitness hΩ hΩb hN)‖) atTop (𝓝 0) := by
  apply uniform_C1_approximation_H1 hΩ hΩb hN
    (fun n => (mollified_contDiff hN.continuous (delta_n_pos n)).of_le (by norm_cast))
    (fun n => mul_nonneg hH (Real.rpow_nonneg (delta_n_pos n).le _))
    (mollified_dyadic_error_tendsto_zero hα)
  intro n x hx
  have hxr : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hΩR hx)
  obtain ⟨hv,hd⟩ := mollified_C1_error hN (delta_n_pos n) (delta_n_le_one n) hH hα.le hh hxr
  exact ⟨hv.trans (mul_le_of_le_one_right (mul_nonneg hH (Real.rpow_nonneg (delta_n_pos n).le _))
    (delta_n_le_one n)),hd⟩

end RadialPower.SignedGreen
