import LinearPhysicalHessianOperator
import Mathlib.MeasureTheory.Function.Holder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

def scalarLpMultiplier (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (b : E → ℝ) (hb : MemLp b ∞ volume) :
    Lp ℝ p (volume : Measure E) →L[ℝ] Lp ℝ p (volume : Measure E) :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL volume ∞ p p (hb.toLp b)

theorem scalarLpMultiplier_coeFn (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (b : E → ℝ) (hb : MemLp b ∞ volume) (F : Lp ℝ p (volume : Measure E)) :
    (scalarLpMultiplier p b hb F : E → ℝ) =ᵐ[volume] fun x => b x * F x := by
  filter_upwards [ContinuousLinearMap.coeFn_holder (r := p) (ContinuousLinearMap.mul ℝ ℝ)
    (hb.toLp b) F, hb.coeFn_toLp] with x hx hbx
  exact hx.trans (by simp only [hbx,ContinuousLinearMap.mul_apply'])

theorem scalarLpMultiplier_norm_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (b : E → ℝ) (hb : MemLp b ∞ volume) {B : ℝ} (hB : 0 ≤ B)
    (hbB : ∀ᵐ x ∂volume, |b x| ≤ B) : ‖scalarLpMultiplier p b hb‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro F
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [scalarLpMultiplier_coeFn p b hb F, hbB] with x hx hbx
  rw [hx, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hbx (norm_nonneg _)

theorem scalarLpMultiplier_compatible {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (b : E → ℝ) (hb : MemLp b ∞ volume)
    {F : Lp ℝ p (volume : Measure E)} {G : Lp ℝ q (volume : Measure E)}
    (hFG : (F : E → ℝ) =ᵐ[volume] (G : E → ℝ)) :
    (scalarLpMultiplier p b hb F : E → ℝ) =ᵐ[volume]
      (scalarLpMultiplier q b hb G : E → ℝ) := by
  filter_upwards [scalarLpMultiplier_coeFn p b hb F,
    scalarLpMultiplier_coeFn q b hb G,hFG] with x hx hy hxy
  rw [hx,hy,hxy]

end RadialPower.ProjectedLinear
