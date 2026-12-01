import PdeEnergyLogKernelMoment
import LaplaceMoments

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Set MeasureTheory Real Metric

namespace PlanarPDE.GreenQuotient

theorem image_scaled_exp_neg {D : ℝ} (hD : 0 < D) :
    (fun t : ℝ => D * exp (-t)) '' Ioi 0 = Ioo 0 D := by
  ext r
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨mul_pos hD (exp_pos _), ?_⟩
    have he : exp (-t) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos ht)
    nlinarith
  · intro hr
    have hp : 0 < r / D := div_pos hr.1 hD
    have hl : r / D < 1 := (div_lt_one hD).mpr hr.2
    refine ⟨-log (r/D), neg_pos.mpr (log_neg hp hl), ?_⟩
    simp only [neg_neg, exp_log hp]
    field_simp

theorem radial_log_power_to_gamma {D h : ℝ} (hD : 0 < D) (hh : 0 < h) :
    (∫ r in Ioo 0 D, r * (log (D/r))^h) =
      D^2 * (Gamma (h+1) / (2:ℝ)^(h+1)) := by
  rw [← image_scaled_exp_neg hD]
  have hd (t : ℝ) :
      HasDerivAt (fun t : ℝ => D * exp (-t)) (-D * exp (-t)) t := by
    simpa using ((hasDerivAt_id t).neg.exp.const_mul D)
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun x _ y _ hxy => neg_injective (exp_injective (mul_left_cancel₀ hD.ne' hxy)))]
  have heq : (∫ t in Ioi 0,
      |-D * exp (-t)| • ((D * exp (-t)) * (log (D / (D * exp (-t))))^h)) =
      D^2 * ∫ t in Ioi 0, t^h * exp (-(2*t)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _ht
    dsimp only
    have hratio : D / (D * exp (-t)) = (exp (-t))⁻¹ := by field_simp
    rw [hratio, log_inv, log_exp]
    simp only [neg_neg, abs_mul, abs_neg, abs_of_pos hD,
      abs_of_pos (exp_pos _), smul_eq_mul]
    rw [show -(2*t) = -t + -t by ring, exp_add]
    ring
  rw [heq]
  have hgamma := integral_rpow_mul_exp_neg_mul_Ioi
    (a := h+1) (r := 2) (by linarith) (by norm_num)
  simp only [add_sub_cancel_right] at hgamma
  rw [hgamma]
  congr 1
  rw [one_div, inv_rpow (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem logarithmic_disk_moment_exact {D h : ℝ} (hD : 0 < D) (hh : 0 < h) :
    IntegrableOn (fun x : Plane => (log (D/‖x‖))^h) (ball 0 D) ∧
      (∫ x : Plane in ball 0 D, (log (D/‖x‖))^h) =
        2*Real.pi*D^2 * Gamma (h+1) / (2:ℝ)^(h+1) := by
  refine ⟨(PlanarPDE.logarithmic_disk_moment hD hh).1, ?_⟩
  rw [disk_integral_norm_Ioo (fun t : ℝ => (log (D/t))^h) D,
    radial_log_power_to_gamma hD hh]
  ring

end PlanarPDE.GreenQuotient
