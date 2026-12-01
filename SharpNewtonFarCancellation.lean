import SharpOddNewtonAlgebra
import Mathlib.Tactic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

namespace RadialPower.SharpSchauder

open DifferentialGeometry.Analysis MeasureTheory Set Metric

theorem log_distance_far_difference {R : ℝ} (hR : 0 < R)
    {z w : ℂ} (hz : 2 * R ≤ ‖z‖) (hw : ‖w‖ ≤ R) :
    |Real.log ‖z - w‖ - Real.log ‖z‖| ≤ 2 * ‖w‖ / ‖z‖ := by
  have hb : 0 < ‖z‖ := by linarith
  have hc : 0 ≤ ‖w‖ := norm_nonneg w
  have hab : ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
  have hba : ‖z‖ - ‖w‖ ≤ ‖z - w‖ := norm_sub_norm_le z w
  have hhalf : ‖z‖ / 2 ≤ ‖z - w‖ := by linarith
  have ha : 0 < ‖z - w‖ := by linarith
  have hupper :
      Real.log ‖z - w‖ - Real.log ‖z‖ ≤ ‖w‖ / ‖z‖ := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb)] at hlog
    have hratio : ‖z - w‖ / ‖z‖ - 1 ≤ ‖w‖ / ‖z‖ := by
      apply (sub_le_iff_le_add).2
      apply (div_le_iff₀ hb).2
      field_simp
      nlinarith
    exact hlog.trans hratio
  have hlower :
      Real.log ‖z‖ - Real.log ‖z - w‖ ≤ ‖w‖ / ‖z - w‖ := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div (ne_of_gt hb) (ne_of_gt ha)] at hlog
    have hratio : ‖z‖ / ‖z - w‖ - 1 ≤ ‖w‖ / ‖z - w‖ := by
      apply (sub_le_iff_le_add).2
      apply (div_le_iff₀ ha).2
      field_simp
      nlinarith
    exact hlog.trans hratio
  have hsmall : ‖w‖ / ‖z‖ ≤ 2 * ‖w‖ / ‖z‖ := by
    apply (div_le_div_iff_of_pos_right hb).2
    linarith
  have hlarge : ‖w‖ / ‖z - w‖ ≤ 2 * ‖w‖ / ‖z‖ := by
    apply (div_le_div_iff₀ ha hb).2
    nlinarith
  apply abs_le.mpr
  constructor
  · have h := hlower.trans hlarge
    linarith
  · exact hupper.trans hsmall

theorem zero_mass_logarithmicPotential_far_bound
    {g : ℂ → ℝ} {R : ℝ} (hR : 0 < R) (hg : Integrable g)
    (hs : ∀ w : ℂ, w ∉ closedBall (0 : ℂ) R → g w = 0)
    (hzero : (∫ w : ℂ, g w) = 0)
    {z : ℂ} (hz : 2 * R ≤ ‖z‖) :
    Integrable (fun w : ℂ => g w * Real.log ‖z - w‖) ∧
      |logarithmicPotential g z| ≤
        (R / (Real.pi * ‖z‖)) * (∫ w : ℂ, ‖g w‖) := by
  have hb : 0 < ‖z‖ := by linarith
  let C : ℝ := 2 * R / ‖z‖
  let E : ℂ → ℝ :=
    fun w => g w * (Real.log ‖z - w‖ - Real.log ‖z‖)
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hlog : Measurable (fun w : ℂ => Real.log ‖z - w‖) :=
    ((continuous_const.sub continuous_id).norm.measurable).log
  have hkernel :
      Measurable (fun w : ℂ => Real.log ‖z - w‖ - Real.log ‖z‖) :=
    hlog.sub measurable_const
  have hbound : ∀ w : ℂ, ‖E w‖ ≤ C * ‖g w‖ := by
    intro w
    by_cases hw : w ∈ closedBall (0 : ℂ) R
    · have hwR : ‖w‖ ≤ R := by
        simpa only [mem_closedBall, dist_zero_right] using hw
      have hd := log_distance_far_difference hR hz hwR
      have hr : 2 * ‖w‖ / ‖z‖ ≤ C := by
        dsimp [C]
        apply (div_le_div_iff_of_pos_right hb).2
        linarith
      calc
        ‖E w‖ =
            ‖g w‖ * |Real.log ‖z - w‖ - Real.log ‖z‖| := by
          simp only [E, norm_mul, Real.norm_eq_abs]
        _ ≤ ‖g w‖ * C :=
          mul_le_mul_of_nonneg_left (hd.trans hr) (norm_nonneg (g w))
        _ = C * ‖g w‖ := mul_comm _ _
    · simp [E, hs w hw]
  have hmajor : Integrable (fun w : ℂ => C * ‖g w‖) :=
    hg.norm.const_mul C
  have hE : Integrable E := by
    apply hmajor.mono'
      (hg.aestronglyMeasurable.mul hkernel.aestronglyMeasurable)
    exact Filter.Eventually.of_forall hbound
  have horiginal :
      Integrable (fun w : ℂ => g w * Real.log ‖z - w‖) := by
    convert! hE.add (hg.mul_const (Real.log ‖z‖)) using 1
    funext w
    dsimp [E]
    ring
  have hintegral :
      (∫ w : ℂ, g w * Real.log ‖z - w‖) = ∫ w : ℂ, E w := by
    calc
      (∫ w : ℂ, g w * Real.log ‖z - w‖) =
          (∫ w : ℂ, E w + g w * Real.log ‖z‖) := by
        congr 1
        funext w
        dsimp [E]
        ring
      _ = (∫ w : ℂ, E w) +
          (∫ w : ℂ, g w * Real.log ‖z‖) :=
        integral_add hE (hg.mul_const (Real.log ‖z‖))
      _ = ∫ w : ℂ, E w := by
        rw [integral_mul_const, hzero]
        simp
  have hEI :
      |∫ w : ℂ, E w| ≤ ∫ w : ℂ, C * ‖g w‖ := by
    calc
      |∫ w : ℂ, E w| = ‖∫ w : ℂ, E w‖ := by
        rw [Real.norm_eq_abs]
      _ ≤ ∫ w : ℂ, ‖E w‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ w : ℂ, C * ‖g w‖ :=
        integral_mono hE.norm hmajor hbound
  have hpotential :
      logarithmicPotential g z =
        -(1 / (2 * Real.pi)) * (∫ w : ℂ, E w) := by
    unfold logarithmicPotential
    rw [hintegral]
  refine ⟨horiginal, ?_⟩
  calc
    |logarithmicPotential g z| =
        (1 / (2 * Real.pi)) * |∫ w : ℂ, E w| := by
      rw [hpotential, abs_mul, abs_neg]
      rw [abs_of_pos (by positivity : 0 < (1 : ℝ) / (2 * Real.pi))]
    _ ≤ (1 / (2 * Real.pi)) * (∫ w : ℂ, C * ‖g w‖) :=
      mul_le_mul_of_nonneg_left hEI (by positivity)
    _ = (R / (Real.pi * ‖z‖)) * (∫ w : ℂ, ‖g w‖) := by
      rw [integral_const_mul]
      dsimp [C]
      field_simp [ne_of_gt hb, ne_of_gt Real.pi_pos]

end RadialPower.SharpSchauder
