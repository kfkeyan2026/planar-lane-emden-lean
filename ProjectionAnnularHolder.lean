import ProjectionNormJets
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionSpatial

/-- A ball of half the inner radius around an inner-annulus point lies
in the thick annulus. No convexity of the annulus is assumed. -/
theorem ball_inside_thick_annulus {d R : ℝ} (hd : 0 < d)
    {ξ x z : Plane} (hx : d ≤ ‖x-ξ‖) (hxR : ‖x-ξ‖ ≤ R)
    (hz : z ∈ Metric.closedBall x (d/2)) :
    d/2 ≤ ‖z-ξ‖ ∧ ‖z-ξ‖ ≤ R+d := by
  have hzx : ‖z-x‖ ≤ d/2 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  have hxz : ‖x-z‖ ≤ d/2 := by simpa only [norm_sub_rev] using hzx
  have hlow := norm_sub_le_norm_sub_add_norm_sub x z ξ
  have hupp := norm_sub_le_norm_sub_add_norm_sub z x ξ
  constructor <;> linarith

/-- The near-point Hessian estimate uses the actual derivative of the
actual second Frechet derivative and its third-derivative operator norm. -/
theorem annular_hessian_near_lipschitz {d R L : ℝ} (hd : 0 < d)
    {f : Plane → ℝ} {ξ x y : Plane}
    (hf : ∀ z : Plane, d/2 ≤ ‖z-ξ‖ → ‖z-ξ‖ ≤ R+d → ContDiffAt ℝ 3 f z)
    (hb : ∀ z : Plane, d/2 ≤ ‖z-ξ‖ → ‖z-ξ‖ ≤ R+d →
      ‖iteratedFDeriv ℝ 3 f z‖ ≤ L)
    (hx : d ≤ ‖x-ξ‖) (hxR : ‖x-ξ‖ ≤ R) (hxy : ‖y-x‖ ≤ d/2) :
    ‖iteratedFDeriv ℝ 2 f y-iteratedFDeriv ℝ 2 f x‖ ≤ L*‖y-x‖ := by
  apply (convex_closedBall x (d/2)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (s := Metric.closedBall x (d/2))
  · intro z hz
    obtain ⟨hzlo,hzhi⟩ := ball_inside_thick_annulus hd hx hxR hz
    exact (hf z hzlo hzhi).differentiableAt_iteratedFDeriv (by norm_num)
  · intro z hz
    obtain ⟨hzlo,hzhi⟩ := ball_inside_thick_annulus hd hx hxR hz
    simpa only [norm_fderiv_iteratedFDeriv] using hb z hzlo hzhi
  · exact Metric.mem_closedBall_self (by positivity)
  · simpa only [Metric.mem_closedBall, dist_eq_norm] using hxy

/-- A common Holder constant for the genuine Hessian on the inner annulus.
Only local C3 regularity and true jets on the thick annulus are inputs.
The constant is chosen before f, L, the centre and both spatial points. -/
theorem annular_hessian_holder {d R α : ℝ} (hd : 0 < d)
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : Plane → ℝ) (L : ℝ) (ξ : Plane), 0 ≤ L →
      (∀ z : Plane, d/2 ≤ ‖z-ξ‖ → ‖z-ξ‖ ≤ R+d → ContDiffAt ℝ 3 f z) →
      (∀ z : Plane, d/2 ≤ ‖z-ξ‖ → ‖z-ξ‖ ≤ R+d →
        ∀ n : ℕ, n ≤ 3 → ‖iteratedFDeriv ℝ n f z‖ ≤ L) →
      ∀ x y : Plane, d ≤ ‖x-ξ‖ → ‖x-ξ‖ ≤ R →
        d ≤ ‖y-ξ‖ → ‖y-ξ‖ ≤ R →
      ‖iteratedFDeriv ℝ 2 f y-iteratedFDeriv ℝ 2 f x‖ ≤ K*L*‖y-x‖^α := by
  let a : ℝ := (d/2)^(1-α)
  let b : ℝ := 2/(d/2)^α
  have hd2 : 0 < d/2 := by positivity
  have ha : 0 < a := Real.rpow_pos_of_pos hd2 _
  have hb : 0 < b := div_pos (by norm_num) (Real.rpow_pos_of_pos hd2 _)
  refine ⟨a+b,by positivity,?_⟩
  intro f L ξ hL hf hj x y hx hxR hy hyR
  have ht : 0 ≤ ‖y-x‖ := norm_nonneg _
  have htα : 0 ≤ ‖y-x‖^α := Real.rpow_nonneg ht _
  by_cases hnear : ‖y-x‖ ≤ d/2
  · have hlocal := annular_hessian_near_lipschitz hd hf
      (fun z hz hzR => hj z hz hzR 3 (by norm_num)) hx hxR hnear
    have hfactor : ‖y-x‖ ≤ a*‖y-x‖^α := by
      calc
        ‖y-x‖ = ‖y-x‖^(1-α)*‖y-x‖^α := by
          rw [← Real.rpow_add_of_nonneg ht (by linarith) hα.le,sub_add_cancel,Real.rpow_one]
        _ ≤ a*‖y-x‖^α := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow ht hnear (by linarith)) htα
    calc
      _ ≤ L*‖y-x‖ := hlocal
      _ ≤ L*(a*‖y-x‖^α) := mul_le_mul_of_nonneg_left hfactor hL
      _ ≤ (a+b)*L*‖y-x‖^α := by nlinarith [mul_nonneg hb.le hL]
  · have hxthick : d/2 ≤ ‖x-ξ‖ ∧ ‖x-ξ‖ ≤ R+d := by constructor <;> linarith
    have hythick : d/2 ≤ ‖y-ξ‖ ∧ ‖y-ξ‖ ≤ R+d := by constructor <;> linarith
    have hxnorm := hj x hxthick.1 hxthick.2 2 (by norm_num)
    have hynorm := hj y hythick.1 hythick.2 2 (by norm_num)
    have hrough : ‖iteratedFDeriv ℝ 2 f y-iteratedFDeriv ℝ 2 f x‖ ≤ 2*L := by
      exact (norm_sub_le _ _).trans (by linarith)
    have hpower : (d/2)^α ≤ ‖y-x‖^α :=
      Real.rpow_le_rpow hd2.le (le_of_not_ge hnear) hα.le
    have hscale : 2*L ≤ b*L*‖y-x‖^α := by
      calc
        2*L = b*L*(d/2)^α := by dsimp [b]; field_simp
        _ ≤ b*L*‖y-x‖^α := mul_le_mul_of_nonneg_left hpower (mul_nonneg hb.le hL)
    calc
      _ ≤ 2*L := hrough
      _ ≤ b*L*‖y-x‖^α := hscale
      _ ≤ (a+b)*L*‖y-x‖^α := by nlinarith [mul_nonneg ha.le hL]

end RadialPower.ProjectionSpatial

#print axioms RadialPower.ProjectionSpatial.ball_inside_thick_annulus
#print axioms RadialPower.ProjectionSpatial.annular_hessian_near_lipschitz
#print axioms RadialPower.ProjectionSpatial.annular_hessian_holder
