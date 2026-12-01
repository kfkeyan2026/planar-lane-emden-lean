import LinearAngularDirectionIntegral
import LinearDirectionalHilbertAverage
import LinearRotatedHilbertL2Multiplier

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace RadialPower.ProjectedLinear
local notation "P" => ℝ×ℝ

def directionalFourierKernel (i : Fin 2) (θ : ℝ) (ξ : P) : ℂ :=
  (((1/4 : ℝ)*directionalHilbertWeight i θ*
    Real.sign (-ξ.1*Real.sin θ+ξ.2*Real.cos θ) : ℝ):ℂ)*Complex.I

def directionalRieszSymbol (i : Fin 2) (ξ : P) : ℂ :=
  Complex.I*((if i=0 then ξ.1 else ξ.2)/‖(⟨ξ.1,ξ.2⟩:ℂ)‖ : ℝ)

private theorem realSign_measurable : Measurable Real.sign := by
  have he : Real.sign = (fun x : ℝ => if x=0 then 0 else if x≤0 then -1 else 1) := by
    funext x
    rcases lt_trichotomy x 0 with h|h|h
    · simp [h.ne,h.le,Real.sign_of_neg h]
    · simp [h,Real.sign_zero]
    · simp [h.ne',not_le_of_gt h,Real.sign_of_pos h]
  rw [he]
  exact measurable_const.ite (measurableSet_eq_fun measurable_id measurable_const)
    (measurable_const.ite (measurableSet_le measurable_id measurable_const) measurable_const)

private theorem realSign_abs_le (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [Real.sign_of_neg h]
  · simp [h,Real.sign_zero]
  · simp [Real.sign_of_pos h]

theorem directionalFourierKernel_measurable (i : Fin 2) :
    Measurable (Function.uncurry (directionalFourierKernel i)) := by
  have hc : Continuous (fun z : ℝ×P => -z.2.1*Real.sin z.1+z.2.2*Real.cos z.1) := by fun_prop
  have hw : Continuous (fun z : ℝ×P => directionalHilbertWeight i z.1) :=
    (directionalHilbertWeight_continuous i).comp continuous_fst
  exact ((Complex.measurable_ofReal.comp
    ((measurable_const.mul hw.measurable).mul (realSign_measurable.comp hc.measurable))).mul measurable_const)

theorem directionalFourierKernel_norm_le (i : Fin 2) (θ : ℝ) (ξ : P) :
    ‖directionalFourierKernel i θ ξ‖ ≤ 1 := by
  rw [directionalFourierKernel,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/4)]
  calc
    _ ≤ (1/4 : ℝ)*1*1 := mul_le_mul (mul_le_mul_of_nonneg_left
      (directionalHilbertWeight_abs_le i θ) (by norm_num)) (realSign_abs_le _) (abs_nonneg _) (by norm_num)
    _ ≤ 1 := by norm_num

/-- The exact averaged symbol includes the zero frequency without any exceptional-set argument. -/
theorem directionalFourierKernel_integral (i : Fin 2) (ξ : P) :
    (∫ θ in (0:ℝ)..2*Real.pi, directionalFourierKernel i θ ξ) = directionalRieszSymbol i ξ := by
  have h := rotated_vertical_direction_integrals ξ
  have hw : (∫ θ in (0:ℝ)..2*Real.pi, directionalHilbertWeight i θ*
      Real.sign (-ξ.1*Real.sin θ+ξ.2*Real.cos θ)) =
      4*(if i=0 then ξ.1 else ξ.2)/‖(⟨ξ.1,ξ.2⟩:ℂ)‖ := by
    by_cases hi : i=0
    · simpa only [directionalHilbertWeight,if_pos hi] using h.1
    · simpa only [directionalHilbertWeight,if_neg hi] using h.2
  unfold directionalFourierKernel
  rw [intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_ofReal]
  have he : (fun θ => (1/4 : ℝ)*directionalHilbertWeight i θ*
      Real.sign (-ξ.1*Real.sin θ+ξ.2*Real.cos θ)) =
      fun θ => (1/4 : ℝ)*(directionalHilbertWeight i θ*
      Real.sign (-ξ.1*Real.sin θ+ξ.2*Real.cos θ)) := by funext θ; ring
  rw [he,intervalIntegral.integral_const_mul,hw]
  unfold directionalRieszSymbol
  push_cast
  ring

end RadialPower.ProjectedLinear
