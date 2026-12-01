import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set MeasureTheory

namespace RadialPower.SignedGreen

/-- Interpolating two genuine bounds gives the locally integrable singular
majorant used for bounded-data logarithmic potentials. -/
theorem interpolate_inverse_bounds {D h r a : ℝ}
    (hD : 0 ≤ D) (hh : 0 ≤ h) (hr : 0 < r) (ha : 0 < a) (ha1 : a < 1)
    (hfirst : D ≤ 2 * r ^ (-1 : ℝ))
    (hsecond : D ≤ 2 * h * r ^ (-2 : ℝ)) :
    D ≤ 2 * h ^ a * r ^ (-1-a) := by
  let d := D / 2
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hda : d ≤ r ^ (-1 : ℝ) := by dsimp [d]; linarith
  have hdb : d ≤ h * r ^ (-2 : ℝ) := by dsimp [d]; linarith
  have hprod : d ≤ (r ^ (-1 : ℝ)) ^ (1-a) * (h*r^(-2 : ℝ)) ^ a := by
    by_cases hd0 : d=0
    · rw [hd0]; positivity
    have hdp : 0<d := lt_of_le_of_ne hd (Ne.symm hd0)
    calc
      d = d^(1-a)*d^a := by rw [← Real.rpow_add hdp]; simp
      _ ≤ (r ^ (-1 : ℝ)) ^ (1-a) * (h*r^(-2 : ℝ)) ^ a :=
        mul_le_mul (Real.rpow_le_rpow hd hda (by linarith))
          (Real.rpow_le_rpow hd hdb ha.le) (Real.rpow_nonneg hd _) (by positivity)
  have he : (r ^ (-1 : ℝ)) ^ (1-a) * (h*r^(-2 : ℝ)) ^ a =
      h^a * r^(-1-a) := by
    rw [Real.mul_rpow hh (by positivity), ← Real.rpow_mul hr.le,
      ← Real.rpow_mul hr.le]
    rw [mul_left_comm, ← Real.rpow_add hr,
      show (-1 : ℝ)*(1-a)+(-2)*a = -1-a by ring]
  rw [he] at hprod
  dsimp [d] at hprod
  nlinarith

private theorem complex_inverse_holder_ordered {z w : ℂ} {a : ℝ}
    (hz : z≠0) (hw : w≠0) (ha : 0<a) (ha1 : a<1) (hzw : ‖z‖≤‖w‖) :
    ‖z⁻¹-w⁻¹‖ ≤ 2*‖z-w‖^a*‖z‖^(-1-a) := by
  have hzN : 0<‖z‖ := norm_pos_iff.mpr hz
  have hwN : 0<‖w‖ := norm_pos_iff.mpr hw
  apply interpolate_inverse_bounds (norm_nonneg _) (norm_nonneg _) hzN ha ha1
  · rw [Real.rpow_neg_one]
    calc
      ‖z⁻¹-w⁻¹‖ ≤ ‖z⁻¹‖+‖w⁻¹‖ := norm_sub_le _ _
      _ ≤ 2*‖z‖⁻¹ := by
        simp only [norm_inv]
        have hi := one_div_le_one_div_of_le hzN hzw
        simp only [one_div] at hi
        linarith
  · have hex : ‖z⁻¹-w⁻¹‖ = ‖z-w‖/(‖z‖*‖w‖) := by
      rw [inv_sub_inv hz hw,norm_div,norm_mul,norm_sub_rev]
    have hb : ‖z-w‖/(‖z‖*‖w‖) ≤ ‖z-w‖/(‖z‖*‖z‖) :=
      div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hzN hzN)
        (mul_le_mul_of_nonneg_left hzw hzN.le)
    have hp : ‖z‖ ^ (-2 : ℝ) = (‖z‖*‖z‖)⁻¹ := by
      rw [Real.rpow_neg hzN.le,Real.rpow_two,pow_two]
    rw [hex,hp]
    simp only [div_eq_mul_inv] at hb ⊢
    nlinarith [mul_nonneg (norm_nonneg (z-w)) (inv_nonneg.mpr (mul_nonneg hzN.le hzN.le))]

/-- A direct inverse-kernel Hölder bound. The singular power has exponent below
2 whenever a<1, so it is locally integrable in the plane. -/
theorem complex_inverse_holder {z w : ℂ} {a : ℝ}
    (hz : z≠0) (hw : w≠0) (ha : 0<a) (ha1 : a<1) :
    ‖z⁻¹-w⁻¹‖ ≤ 2*‖z-w‖^a*(‖z‖^(-1-a)+‖w‖^(-1-a)) := by
  rcases le_total ‖z‖ ‖w‖ with hzw | hwz
  · have hb := complex_inverse_holder_ordered hz hw ha ha1 hzw
    nlinarith [Real.rpow_nonneg (norm_nonneg w) (-1-a),
      mul_nonneg (by positivity : 0≤2*‖z-w‖^a) (Real.rpow_nonneg (norm_nonneg w) (-1-a))]
  · have hb := complex_inverse_holder_ordered hw hz ha ha1 hwz
    rw [norm_sub_rev w⁻¹ z⁻¹,norm_sub_rev w z] at hb
    nlinarith [Real.rpow_nonneg (norm_nonneg z) (-1-a),
      mul_nonneg (by positivity : 0≤2*‖z-w‖^a) (Real.rpow_nonneg (norm_nonneg z) (-1-a))]

end RadialPower.SignedGreen


