import RadialShootingOrdering

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower.LinearInverse

/-- The regular four-dimensional radial equation obtained by dividing an
angular mode of frequency one by r. No integral or sign data are assumed. -/
structure FourRadialEquation (w dw f : ℝ → ℝ) : Prop where
  continuous : ContinuousOn w (Ici 0)
  continuous_slope : ContinuousOn dw (Ici 0)
  continuous_source : ContinuousOn f (Ici 0)
  derivative : ∀ r ≥ 0, HasDerivAt w (dw r) r
  equation : ∀ r > 0, HasDerivAt dw (f r - 3 * dw r / r) r

namespace FourRadialEquation

variable {w dw f : ℝ → ℝ} (h : FourRadialEquation w dw f)
include h

theorem slope_eq_deriv {r : ℝ} (hr : 0 ≤ r) : dw r = deriv w r :=
  (h.derivative r hr).deriv.symm

theorem flux_derivative {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => t ^ 3 * dw t) (r ^ 3 * f r) r := by
  convert! ((hasDerivAt_id r).pow 3).mul (h.equation r hr) using 1
  simp only [id_eq, Pi.pow_apply]
  field_simp
  ring

theorem flux {r : ℝ} (hr : 0 ≤ r) :
    r ^ 3 * dw r = ∫ t in 0..r, t ^ 3 * f t := by
  have hc : ContinuousOn (fun t => t ^ 3 * dw t) (Icc 0 r) :=
    (continuousOn_id.pow 3).mul (h.continuous_slope.mono (fun _ ht => ht.1))
  have hi : IntervalIntegrable (fun t => t ^ 3 * f t) volume 0 r :=
    ((continuousOn_id.pow 3).mul
      (h.continuous_source.mono (fun _ (ht : _ ∈ Icc 0 r) => ht.1))).intervalIntegrable_of_Icc hr
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hc
    (fun t ht => h.flux_derivative ht.1) hi
  simpa only [zero_pow (by norm_num : 3 ≠ 0), zero_mul, sub_zero] using ht.symm

theorem slope_pos {r : ℝ} (hr : 0 < r)
    (hf : ∀ t ∈ Ioo 0 r, 0 < f t) : 0 < dw r := by
  have hi : IntervalIntegrable (fun t => t ^ 3 * f t) volume 0 r :=
    ((continuousOn_id.pow 3).mul
      (h.continuous_source.mono (fun _ (ht : _ ∈ Icc 0 r) => ht.1))).intervalIntegrable_of_Icc hr.le
  have hm := intervalIntegral.intervalIntegral_pos_of_pos_on hi
    (fun t ht => mul_pos (pow_pos ht.1 3) (hf t ht)) hr
  rw [← h.flux hr.le] at hm
  exact pos_of_mul_pos_right hm (pow_nonneg hr.le 3)

theorem strictMonoOn_Icc {R : ℝ} (hf : ∀ t ∈ Ioo 0 R, 0 < f t) :
    StrictMonoOn w (Icc 0 R) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (h.continuous.mono (fun _ ht => ht.1))
  intro r hr
  rw [interior_Icc] at hr
  rw [← h.slope_eq_deriv hr.1.le]
  exact h.slope_pos hr.1 (fun t ht => hf t ⟨ht.1, ht.2.trans hr.2⟩)

theorem neg : FourRadialEquation (-w) (-dw) (-f) where
  continuous := h.continuous.neg
  continuous_slope := h.continuous_slope.neg
  continuous_source := h.continuous_source.neg
  derivative := fun r hr => (h.derivative r hr).neg
  equation := by
    intro r hr
    convert! (h.equation r hr).neg using 1
    simp only [Pi.neg_apply]
    ring

theorem sub {v dv g : ℝ → ℝ} (hv : FourRadialEquation v dv g) :
    FourRadialEquation (w-v) (dw-dv) (f-g) where
  continuous := h.continuous.sub hv.continuous
  continuous_slope := h.continuous_slope.sub hv.continuous_slope
  continuous_source := h.continuous_source.sub hv.continuous_source
  derivative := fun r hr => (h.derivative r hr).sub (hv.derivative r hr)
  equation := by
    intro r hr
    convert! (h.equation r hr).sub (hv.equation r hr) using 1
    simp only [Pi.sub_apply]
    ring

theorem const_mul (c : ℝ) :
    FourRadialEquation (fun r => c*w r) (fun r => c*dw r) (fun r => c*f r) where
  continuous := continuousOn_const.mul h.continuous
  continuous_slope := continuousOn_const.mul h.continuous_slope
  continuous_source := continuousOn_const.mul h.continuous_source
  derivative := fun r hr => (h.derivative r hr).const_mul c
  equation := by
    intro r hr
    convert! (h.equation r hr).const_mul c using 1
    ring

end FourRadialEquation
end RadialPower.LinearInverse
