import LinearRotatedLpOperator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace RadialPower.ProjectedLinear
local notation "μ" => Measure.prod (volume:Measure ℝ) (volume:Measure ℝ)
variable (p:ℝ≥0∞) [Fact (1 ≤ p)] (hp:p≠⊤)
variable (T:Lp ℝ p μ →L[ℝ] Lp ℝ p μ) (w:ℝ→ℝ) (hw:Continuous w)

include hp hw in
theorem rotationAverage_integrable (f:Lp ℝ p μ) :
    IntervalIntegrable (fun θ=>w θ • planeRotatedLpOperator p T θ f) volume 0 (2*Real.pi) :=
  (hw.smul (planeRotatedLpOperator_strong_continuous p hp T f)).intervalIntegrable _ _

/-- The average is defined for each genuine Lp datum. It does not require
or assert Bochner measurability of the operator-valued rotation family. -/
def rotationAverageLinear : Lp ℝ p μ →ₗ[ℝ] Lp ℝ p μ where
  toFun:=fun f=>∫θ in (0:ℝ)..2*Real.pi,w θ • planeRotatedLpOperator p T θ f
  map_add':=by
    intro f g
    simp only [map_add,smul_add]
    exact intervalIntegral.integral_add (rotationAverage_integrable p hp T w hw f)
      (rotationAverage_integrable p hp T w hw g)
  map_smul':=by
    intro c f
    simp only [RingHom.id_apply,map_smul]
    rw [←intervalIntegral.integral_smul]
    congr 1
    funext θ
    exact smul_comm (w θ) c _

theorem rotationAverageLinear_norm_apply_le {W:ℝ} (hW:0 ≤ W)
    (hwb:∀θ∈Icc (0:ℝ) (2*Real.pi),|w θ| ≤ W) (f:Lp ℝ p μ) :
    ‖rotationAverageLinear p hp T w hw f‖ ≤ (2*Real.pi*W*‖T‖)*‖f‖ := by
  have hpoint:∀θ∈uIoc (0:ℝ) (2*Real.pi),‖w θ • planeRotatedLpOperator p T θ f‖ ≤ W*‖T‖*‖f‖ := by
    intro θ hθ
    have hθ':θ∈Icc (0:ℝ) (2*Real.pi) := by
      have hpos:0 ≤ 2*Real.pi:=by positivity
      have hθ'':θ∈Ioc (0:ℝ) (2*Real.pi):=by simpa only [uIoc_of_le hpos] using hθ
      exact Ioc_subset_Icc_self hθ''
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ W*‖planeRotatedLpOperator p T θ f‖ :=
        mul_le_mul_of_nonneg_right (hwb θ hθ') (norm_nonneg _)
      _ ≤ W*(‖T‖*‖f‖) :=
        mul_le_mul_of_nonneg_left (planeRotatedLpOperator_norm_apply_le p T θ f) hW
      _ = _ := by ring
  have hh:=intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  change ‖∫θ in (0:ℝ)..2*Real.pi,w θ • planeRotatedLpOperator p T θ f‖ ≤ _
  calc
    _ ≤ (W*‖T‖*‖f‖)*|2*Real.pi-0|:=hh
    _ = _ := by rw [sub_zero,abs_of_pos (by positivity : 0 < 2*Real.pi)]; ring

def rotationAverageLp {W:ℝ} (hW:0 ≤ W)
    (hwb:∀θ∈Icc (0:ℝ) (2*Real.pi),|w θ| ≤ W) :
    Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  (rotationAverageLinear p hp T w hw).mkContinuous (2*Real.pi*W*‖T‖)
    (rotationAverageLinear_norm_apply_le p hp T w hw hW hwb)

theorem rotationAverageLp_apply {W:ℝ} (hW:0 ≤ W)
    (hwb:∀θ∈Icc (0:ℝ) (2*Real.pi),|w θ| ≤ W) (f:Lp ℝ p μ) :
    rotationAverageLp p hp T w hw hW hwb f=
      ∫θ in (0:ℝ)..2*Real.pi,w θ • planeRotatedLpOperator p T θ f := rfl

theorem rotationAverageLp_norm_le {W:ℝ} (hW:0 ≤ W)
    (hwb:∀θ∈Icc (0:ℝ) (2*Real.pi),|w θ| ≤ W) :
    ‖rotationAverageLp p hp T w hw hW hwb‖ ≤ 2*Real.pi*W*‖T‖ :=
  (rotationAverageLp p hp T w hw hW hwb).opNorm_le_bound (by positivity)
    (rotationAverageLinear_norm_apply_le p hp T w hw hW hwb)

end RadialPower.ProjectedLinear
