import LinearTestingWeightSmooth
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Metric MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.SharpInverse
open ProjectedLinear RadialShooting
local notation "E" => EuclideanSpace ℝ (Fin 2)

def momentRadialBump : ContDiffBump (0:ℝ) := ⟨1,3/2,by norm_num,by norm_num⟩
def momentCutoff (x:E):ℝ := momentRadialBump ‖x‖
def translationMode (j:Fin 2) (x:E):ℝ := x j/(8+‖x‖^2)

theorem momentCutoff_contDiff : ContDiff ℝ ∞ momentCutoff := by
  change ContDiff ℝ ∞ (fun x:E=>momentRadialBump ‖x‖)
  simpa only [sub_zero] using
    radial_cutoff_contDiff momentRadialBump.contDiff momentRadialBump.eventuallyEq_one (0:E)

theorem momentCutoff_range (x:E):momentCutoff x∈Icc (0:ℝ) 1 :=
  ⟨momentRadialBump.nonneg,momentRadialBump.le_one⟩

theorem momentCutoff_one {x:E} (hx:‖x‖ ≤ 1):momentCutoff x=1 := by
  apply momentRadialBump.one_of_mem_closedBall
  simpa only [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg x),momentRadialBump] using hx

theorem momentCutoff_zero {x:E} (hx:3/2 ≤ ‖x‖):momentCutoff x=0 := by
  apply momentRadialBump.zero_of_le_dist
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg x),momentRadialBump] using hx

theorem momentCutoff_support : tsupport momentCutoff⊆closedBall (0:E) (3/2) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra! h
  exact hx (momentCutoff_zero h.le)

theorem momentCutoff_hasCompactSupport : HasCompactSupport momentCutoff :=
  (isCompact_closedBall (0:E) (3/2)).of_isClosed_subset (isClosed_tsupport _) momentCutoff_support

theorem momentCutoff_support_ball : tsupport momentCutoff⊆ball (0:E) 2 :=
  momentCutoff_support.trans (closedBall_subset_ball (by norm_num))

theorem translationMode_contDiff (j:Fin 2):ContDiff ℝ ∞ (translationMode j) := by
  exact (show ContDiff ℝ ∞ (fun x:E=>x j) by fun_prop).div
    (contDiff_const.add (contDiff_norm_sq ℝ)) (fun x=>by positivity)

theorem translationMode_bound (j:Fin 2) (x:E):|translationMode j x| ≤ 1 :=
  translation_coordinate_bound x j

def momentDensity (x:E):ℝ := Real.exp (equalProfile ‖x‖)*momentCutoff x*(translationMode 0 x)^2
def momentNormalization : ℝ := 2*∫x:E,momentDensity x

theorem momentDensity_continuous : Continuous momentDensity := by
  have he:Continuous (fun x:E=>Real.exp (equalProfile ‖x‖)):=by
    simp_rw [equalProfile_exp]
    exact continuous_const.div ((continuous_const.add (continuous_norm.pow 2)).pow 2)
      (fun x=>by positivity)
  exact (he.mul momentCutoff_contDiff.continuous).mul ((translationMode_contDiff 0).continuous.pow 2)

theorem momentDensity_hasCompactSupport : HasCompactSupport momentDensity :=
  momentCutoff_hasCompactSupport.mul_left.mul_right

theorem momentDensity_integrable : Integrable momentDensity :=
  momentDensity_continuous.integrable_of_hasCompactSupport momentDensity_hasCompactSupport

theorem momentNormalization_pos : 0 < momentNormalization := by
  let e:E:=EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he:‖e‖=1 := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0
  have hτ:momentCutoff e=1:=momentCutoff_one he.le
  have hx:momentDensity e≠0:=by
    dsimp [momentDensity,translationMode]
    rw [hτ,he]
    simp [e]
    positivity
  have hp:=integral_pos_of_integrable_nonneg_nonzero momentDensity_continuous
    momentDensity_integrable
    (show 0 ≤ momentDensity from fun x=>mul_nonneg
      (mul_nonneg (Real.exp_pos _).le (momentCutoff_range x).1) (sq_nonneg _)) hx
  exact mul_pos (by norm_num) hp

end RadialPower.SharpInverse
