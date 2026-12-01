import LinearEntireFourRadial

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower.LinearInverse.FourRadialEquation

variable {w dw f : ℝ → ℝ} (h : FourRadialEquation w dw f)
include h

theorem mixed_flux_derivative {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => t * dw t + 2 * w t) (r * f r) r := by
  convert! ((hasDerivAt_id r).mul (h.equation r hr)).add
    ((h.derivative r hr.le).const_mul 2) using 1
  simp only [id_eq]
  field_simp
  ring

theorem mixed_flux {r : ℝ} (hr : 0 ≤ r) :
    r * dw r + 2 * (w r - w 0) = ∫ t in 0..r, t * f t := by
  have hc : ContinuousOn (fun t => t * dw t + 2 * w t) (Icc 0 r) :=
    (continuousOn_id.mul (h.continuous_slope.mono (fun _ ht => ht.1))).add
      (continuousOn_const.mul (h.continuous.mono (fun _ ht => ht.1)))
  have hi : IntervalIntegrable (fun t => t * f t) volume 0 r :=
    (continuousOn_id.mul
      (h.continuous_source.mono (fun _ (ht : _ ∈ Icc 0 r) => ht.1))).intervalIntegrable_of_Icc hr
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hc
    (fun t ht => h.mixed_flux_derivative ht.1) hi
  simpa only [zero_mul, zero_add, mul_sub, add_sub_assoc] using ht.symm

/-- The dimension-four Volterra kernel is derived from both genuine flux
identities, including the centre value. -/
theorem volterra {r : ℝ} (hr : 0 < r) :
    w r = w 0 + ∫ t in 0..r, (t / 2 - t ^ 3 / (2 * r ^ 2)) * f t := by
  have hfi : IntervalIntegrable (fun t => t * f t) volume 0 r :=
    (continuousOn_id.mul
      (h.continuous_source.mono (fun _ (ht : _ ∈ Icc 0 r) => ht.1))).intervalIntegrable_of_Icc hr.le
  have hgi : IntervalIntegrable (fun t => t ^ 3 * f t) volume 0 r :=
    ((continuousOn_id.pow 3).mul
      (h.continuous_source.mono (fun _ (ht : _ ∈ Icc 0 r) => ht.1))).intervalIntegrable_of_Icc hr.le
  have hi : (∫ t in 0..r, (t / 2 - t ^ 3 / (2 * r ^ 2)) * f t) =
      (∫ t in 0..r, t * f t) / 2 - (∫ t in 0..r, t ^ 3 * f t) / (2 * r ^ 2) := by
    simp_rw [sub_mul, div_mul_eq_mul_div]
    rw [intervalIntegral.integral_sub (hfi.div_const _) (hgi.div_const _),
      intervalIntegral.integral_div, intervalIntegral.integral_div]
  rw [hi, ← h.mixed_flux hr.le, ← h.flux hr.le]
  field_simp
  ring

omit h in
theorem kernel_nonneg_le_radius {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc 0 r) :
    0 ≤ t / 2 - t ^ 3 / (2 * r ^ 2) ∧ t / 2 - t ^ 3 / (2 * r ^ 2) ≤ r := by
  have hpow : t ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
  have hden : 0 < 2 * r ^ 2 := by positivity
  have hfrac : t ^ 3 / (2 * r ^ 2) ≤ t / 2 := by
    apply (div_le_iff₀ hden).2
    nlinarith [mul_le_mul_of_nonneg_left hpow ht.1]
  constructor
  · linarith
  · have hh : 0 ≤ t ^ 3 / (2 * r ^ 2) := div_nonneg (pow_nonneg ht.1 3) hden.le
    linarith [ht.2]

theorem abs_volterra_bound {r : ℝ} (hr : 0 < r) :
    |w r| ≤ |w 0| + ∫ t in 0..r, (t / 2 - t ^ 3 / (2 * r ^ 2)) * |f t| := by
  rw [h.volterra hr]
  apply (abs_add_le _ _).trans
  apply add_le_add_right
  apply (intervalIntegral.abs_integral_le_integral_abs hr.le).trans_eq
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hr.le] at ht
  change |(t / 2 - t ^ 3 / (2 * r ^ 2)) * f t| =
    (t / 2 - t ^ 3 / (2 * r ^ 2)) * |f t|
  rw [abs_mul, abs_of_nonneg (kernel_nonneg_le_radius hr ht).1]

end RadialPower.LinearInverse.FourRadialEquation
