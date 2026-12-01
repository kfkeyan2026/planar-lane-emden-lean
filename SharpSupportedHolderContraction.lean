import SharpHolderLinearComposition
import SharpHalfDiskFoldClamp
import Mathlib.Tactic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section

namespace RadialPower.SharpSchauder

open DifferentialGeometry.Analysis.Schauder Metric
open scoped NNReal

private theorem contraction_lipschitz (t : ℝ) :
    LipschitzWith ‖t⁻¹‖₊ (fun z : ℂ => (t⁻¹ : ℝ) • z) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul]
  simp only [coe_nnnorm]
  exact le_rfl

private theorem contraction_norm_gt_one {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : t < ‖z‖) :
    1 < ‖(t⁻¹ : ℝ) • z‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht.le)]
  have h : (1 : ℝ) < ‖z‖ / t :=
    (lt_div_iff₀ ht).2 (by simpa using hz)
  simpa only [div_eq_mul_inv, mul_comm] using h

def supportedHolderContraction (alpha : NNReal) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) :
    FlatHolderData alpha 1 →L[ℝ] FlatHolderData alpha 1 :=
  (show FlatHolderData alpha 1 →ₗ[ℝ] FlatHolderData alpha 1 from
    { toFun := fun f =>
        ⟨holderPrecomposition (contraction_lipschitz t) f.1, by
          intro z hz
          have hz1 : 1 < ‖z‖ := by
            simpa only [mem_closedBall, dist_zero_right, not_le] using hz
          have hscaled : 1 < ‖(t⁻¹ : ℝ) • z‖ :=
            contraction_norm_gt_one ht (lt_of_le_of_lt ht1 hz1)
          exact f.2 ((t⁻¹ : ℝ) • z) (by
            simpa only [mem_closedBall, dist_zero_right, not_le] using hscaled)⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        exact (holderPrecomposition (contraction_lipschitz t)).map_add f.1 g.1
      map_smul' := by
        intro c f
        apply Subtype.ext
        exact (holderPrecomposition (contraction_lipschitz t)).map_smul c f.1
    }).mkContinuous
      ((1 + ‖t⁻¹‖₊ ^ (alpha : ℝ) : NNReal) : ℝ)
      (by
        intro f
        change
          ‖holderPrecomposition (contraction_lipschitz t) f.1‖ ≤
            ((1 + ‖t⁻¹‖₊ ^ (alpha : ℝ) : NNReal) : ℝ) * ‖f.1‖
        exact
          ((holderPrecomposition (contraction_lipschitz t)).le_opNorm f.1).trans
            (mul_le_mul_of_nonneg_right
              (holderPrecomposition_norm_le
                (F := ℝ) (α := alpha) (contraction_lipschitz t))
              (norm_nonneg f.1)))

@[simp]
theorem supportedHolderContraction_apply (alpha : NNReal) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1)
    (f : FlatHolderData alpha 1) (z : ℂ) :
    (supportedHolderContraction alpha ht ht1 f).1 z =
      f.1 ((t⁻¹ : ℝ) • z) :=
  rfl

theorem supportedHolderContraction_norm_le (alpha : NNReal) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖supportedHolderContraction alpha ht ht1‖ ≤
      ((1 + ‖t⁻¹‖₊ ^ (alpha : ℝ) : NNReal) : ℝ) := by
  apply (supportedHolderContraction alpha ht ht1).opNorm_le_bound
    (NNReal.coe_nonneg _)
  intro f
  change
    ‖holderPrecomposition (contraction_lipschitz t) f.1‖ ≤
      ((1 + ‖t⁻¹‖₊ ^ (alpha : ℝ) : NNReal) : ℝ) * ‖f.1‖
  exact
    ((holderPrecomposition (contraction_lipschitz t)).le_opNorm f.1).trans
      (mul_le_mul_of_nonneg_right
        (holderPrecomposition_norm_le
          (F := ℝ) (α := alpha) (contraction_lipschitz t))
        (norm_nonneg f.1))

theorem supportedHolderContraction_apply_norm_le (alpha : NNReal) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1)
    (f : FlatHolderData alpha 1) :
    ‖supportedHolderContraction alpha ht ht1 f‖ ≤
      (1 + (t⁻¹) ^ (alpha : ℝ)) * ‖f‖ := by
  have hbound :
      ‖supportedHolderContraction alpha ht ht1‖ ≤
        1 + (t⁻¹) ^ (alpha : ℝ) := by
    simpa only [NNReal.coe_add, NNReal.coe_one, NNReal.coe_rpow,
      coe_nnnorm, norm_inv, Real.norm_eq_abs, abs_of_pos ht] using
      supportedHolderContraction_norm_le alpha ht ht1
  exact
    ((supportedHolderContraction alpha ht ht1).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right hbound (norm_nonneg f))

theorem supportedHolderContraction_eq_zero_of_norm_gt
    (alpha : NNReal) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (f : FlatHolderData alpha 1) {z : ℂ} (hz : t < ‖z‖) :
    (supportedHolderContraction alpha ht ht1 f).1 z = 0 := by
  rw [supportedHolderContraction_apply]
  apply f.2
  simpa only [mem_closedBall, dist_zero_right, not_le] using
    contraction_norm_gt_one ht hz

end RadialPower.SharpSchauder
