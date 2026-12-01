import SharpHolderKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter InnerProductSpace MeasureTheory Metric
open scoped Topology RealInnerProductSpace
namespace RadialPower.SharpSchauder
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem plane_log_norm_hasFDerivAt {y : E} (hy : y ≠ 0) :
    HasFDerivAt (fun x : E => Real.log ‖x‖)
      ((‖y‖ ^ 2)⁻¹ • innerSL ℝ y) y := by
  have hsq : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
  have hl := ((hasFDerivAt_id y).norm_sq.log hsq).const_mul (1 / 2 : ℝ)
  have heq : (fun x : E => (1 / 2 : ℝ) * Real.log (‖x‖ ^ 2)) =
      (fun x : E => Real.log ‖x‖) := by
    funext x
    rw [Real.log_pow]
    ring
  simp only [id_eq] at hl
  rw [heq] at hl
  convert! hl using 1
  ext v
  simp
  ring

theorem plane_log_norm_partial {y : E} (hy : y ≠ 0) (i : Fin 2) :
    fderiv ℝ (fun x : E => Real.log ‖x‖) y (EuclideanSpace.single i 1) =
      y i / ‖y‖ ^ 2 := by
  rw [(plane_log_norm_hasFDerivAt hy).fderiv]
  simp only [_root_.smul_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul,
    smul_eq_mul]
  exact mul_comm _ _

/-- These are actual iterated coordinate derivatives of the logarithm away
from its pole, rather than a candidate singular-integral kernel. -/
theorem plane_log_norm_second_partial {y : E} (hy : y ≠ 0) (i j : Fin 2) :
    fderiv ℝ (fun x : E => fderiv ℝ (fun z : E => Real.log ‖z‖) x
      (EuclideanSpace.single i 1)) y (EuclideanSpace.single j 1) =
      ((if i = j then ‖y‖ ^ 2 else 0) - 2 * y i * y j) / ‖y‖ ^ 4 := by
  have he : (fun x : E => fderiv ℝ (fun z : E => Real.log ‖z‖) x
      (EuclideanSpace.single i 1)) =ᶠ[𝓝 y] (fun x : E => x i / ‖x‖ ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hy] with x hx
    exact plane_log_norm_partial hx i
  have hc : HasFDerivAt (fun x : E => x i)
      (innerSL ℝ (EuclideanSpace.single i 1)) y := by
    convert! (innerSL ℝ (EuclideanSpace.single i 1)).hasFDerivAt (x := y) using 1
    funext x
    simp only [innerSL_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
  have hsq : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
  have hd := hc.mul ((hasDerivAt_inv hsq).comp_hasFDerivAt y
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt)
  change HasFDerivAt (fun x : E => x i * (‖x‖ ^ 2)⁻¹) _ y at hd
  simp only [div_eq_mul_inv] at he
  rw [he.fderiv_eq, hd.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, smul_eq_mul,
    starRingEnd_apply, star_trivial, one_mul]
  by_cases hij : i = j
  · subst j
    simp only [PiLp.single_apply, if_true, Function.comp_apply]
    field_simp
    ring
  · simp only [if_neg hij, PiLp.single_apply, if_neg (Ne.symm hij), Function.comp_apply]
    field_simp
    ring

/-- Holder cancellation gives true integrability for the actual nested
coordinate Hessian of log(norm), including its totalized value at the pole. -/
theorem compensated_actual_log_hessian_integrable
    (α R : ℝ) (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ C > (0 : ℝ), ∀ (f : E → ℝ) (H : ℝ), 0 ≤ H → Continuous f →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) → ∀ x (i j : Fin 2),
      IntegrableOn (fun y : E =>
        fderiv ℝ (fun w : E => fderiv ℝ (fun z : E => Real.log ‖z‖) w
          (EuclideanSpace.single i 1)) y (EuclideanSpace.single j 1) *
          (f (x - y) - f x)) (closedBall 0 R) ∧
      |∫ y in closedBall (0 : E) R,
        fderiv ℝ (fun w : E => fderiv ℝ (fun z : E => Real.log ‖z‖) w
          (EuclideanSpace.single i 1)) y (EuclideanSpace.single j 1) *
          (f (x - y) - f x)| ≤ C * H := by
  obtain ⟨C, hC, hbound⟩ := compensated_logHessian_integrable α R hα hα1 hR
  refine ⟨C, hC, ?_⟩
  intro f H hH hf hhold x i j
  have he : (fun y : E =>
        fderiv ℝ (fun w : E => fderiv ℝ (fun z : E => Real.log ‖z‖) w
          (EuclideanSpace.single i 1)) y (EuclideanSpace.single j 1) *
          (f (x - y) - f x)) =
      (fun y : E => logHessianEntry i j y * (f (x - y) - f x)) := by
    funext y
    by_cases hy : y = 0
    · subst y
      simp
    · rw [plane_log_norm_second_partial hy]
      rfl
  simpa only [he] using hbound f H hH hf hhold x i j

end RadialPower.SharpSchauder
