import SharpMomentBump
import ProjectionWeakDataSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Metric MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.SharpInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- One component of the actual equal-component prescribed-moment lifting. -/
def momentLift (δ:ℝ) (ξ:E) (j:Fin 2) (x:E):ℝ :=
  momentCutoff (δ⁻¹ • (x-ξ))*translationMode j (δ⁻¹ • (x-ξ))/momentNormalization

theorem momentLift_contDiff (δ:ℝ) (ξ:E) (j:Fin 2):ContDiff ℝ ∞ (momentLift δ ξ j) := by
  have hh:ContDiff ℝ ∞ (fun x:E=>δ⁻¹ • (x-ξ)):=by fun_prop
  exact ((momentCutoff_contDiff.comp hh).mul ((translationMode_contDiff j).comp hh)).div_const _

theorem momentLift_bound (δ:ℝ) (ξ x:E) (j:Fin 2):
    |momentLift δ ξ j x| ≤ momentNormalization⁻¹ := by
  have hτ:=momentCutoff_range (δ⁻¹ • (x-ξ))
  have hZ:=translationMode_bound j (δ⁻¹ • (x-ξ))
  rw [momentLift,abs_div,abs_mul,abs_of_nonneg hτ.1,abs_of_pos momentNormalization_pos]
  calc
    _ ≤ (1*1)/momentNormalization := div_le_div_of_nonneg_right
      (mul_le_mul hτ.2 hZ (abs_nonneg _) zero_le_one) momentNormalization_pos.le
    _ = _ := by ring

theorem momentLift_zero_of_far {δ:ℝ} (hδ:0 < δ) (ξ:E) (j:Fin 2) {x:E}
    (hx:(3/2)*δ ≤ ‖x-ξ‖):momentLift δ ξ j x=0 := by
  have hn:‖δ⁻¹ • (x-ξ)‖=‖x-ξ‖/δ:=by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hδ]
    ring
  have hτ:momentCutoff (δ⁻¹ • (x-ξ))=0:=momentCutoff_zero (by
    rw [hn]
    exact (le_div_iff₀ hδ).2 hx)
  simp only [momentLift,hτ,zero_mul,zero_div]

theorem momentLift_tsupport {δ:ℝ} (hδ:0 < δ) (ξ:E) (j:Fin 2):
    tsupport (momentLift δ ξ j)⊆closedBall ξ ((3/2)*δ):=by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_eq_norm]
  by_contra! h
  exact hx (momentLift_zero_of_far hδ ξ j h.le)

theorem momentLift_hasCompactSupport {δ:ℝ} (hδ:0 < δ) (ξ:E) (j:Fin 2):
    HasCompactSupport (momentLift δ ξ j):=
  (isCompact_closedBall ξ ((3/2)*δ)).of_isClosed_subset (isClosed_tsupport _)
    (momentLift_tsupport hδ ξ j)

theorem momentLift_support_inner {δ ρ:ℝ} (hδ:0 < δ) (hscale:2*δ ≤ ρ)
    (ξ:E) (j:Fin 2):tsupport (momentLift δ ξ j)⊆ball ξ ρ:=by
  exact (momentLift_tsupport hδ ξ j).trans (closedBall_subset_ball (by nlinarith))

theorem momentLift_zero_outside_domain {δ ρ:ℝ} (hδ:0 < δ) (hscale:2*δ ≤ ρ)
    {Ω:Set E} {ξ:E} (hball:ball ξ ρ⊆Ω) (j:Fin 2) {x:E} (hx:x∉Ω):
    momentLift δ ξ j x=0:=by
  by_contra h
  exact hx (hball (momentLift_support_inner hδ hscale ξ j (subset_closure h)))

theorem momentLift_memH01 {δ ρ:ℝ} (hδ:0 < δ) (hscale:2*δ ≤ ρ)
    {Ω:Set E} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω) {ξ:E}
    (hball:ball ξ ρ⊆Ω) (j:Fin 2):DeGiorgi.MemH01 (momentLift δ ξ j) Ω:=by
  have hw:=ProjectionWeak.contDiff_one_memW1p_two hΩ hb
    ((momentLift_contDiff δ ξ j).of_le (by norm_num))
  simpa using DeGiorgi.memW01p_of_memW1p_of_tsupport_subset hΩ (by norm_num : (1:ℝ)<2)
    (by simpa using hw) (momentLift_hasCompactSupport hδ ξ j)
    ((momentLift_support_inner hδ hscale ξ j).trans hball)

end RadialPower.SharpInverse
