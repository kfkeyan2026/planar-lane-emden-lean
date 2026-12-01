import RadialGreenMoment
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace PlanarRadial

lemma image_exp_neg_Ioi : (fun t : ℝ => exp (-t)) '' Ioi 0 = Ioo 0 1 := by
  ext r
  constructor
  · rintro ⟨t, ht, rfl⟩
    change 0 < t at ht
    exact ⟨exp_pos _, by rw [exp_lt_one_iff]; linarith [ht]⟩
  · intro hr
    refine ⟨-log r, ?_, ?_⟩
    · have := log_neg hr.1 hr.2
      simpa using neg_pos.mpr this
    · simp only [neg_neg, exp_log hr.1]

/-- Exact radial logarithmic Green integral under r = exp(-t). -/
theorem radial_log_integral_to_laplace (g : ℝ → ℝ) :
    (∫ r in 0..1, r * log (1/r) * g r) =
      ∫ t in Ioi 0, t * exp (-(2*t)) * g (exp (-t)) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1), integral_Ioc_eq_integral_Ioo,
    ← image_exp_neg_Ioi]
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-t)) t := by
    convert! ((hasDerivAt_id t).neg.exp) using 1; simp
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun x _ y _ h => neg_injective (exp_injective h))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [abs_neg, abs_of_pos (exp_pos _), smul_eq_mul,
    one_div, log_inv, log_exp, neg_neg]
  rw [show -(2*t) = -t + -t by ring, exp_add]
  ring

/-- Elementary Laplace maximum bound; no Stirling asymptotic is assumed. -/
lemma rpow_mul_exp_neg_le {t p α : ℝ} (ht : 0 < t) (hp : 0 < p) (hα : 0 < α) :
    t^p * exp (-(α*t)) ≤ (p/(exp 1*α))^p := by
  have hh := log_le_sub_one_of_pos (div_pos (mul_pos hα ht) hp)
  rw [log_div (mul_ne_zero hα.ne' ht.ne') hp.ne', log_mul hα.ne' ht.ne'] at hh
  have hh' := mul_le_mul_of_nonneg_right hh hp.le
  simp only [sub_mul, div_mul_cancel₀ _ hp.ne', one_mul] at hh'
  rw [rpow_def_of_pos ht, ← exp_add, rpow_def_of_pos (by positivity)]
  apply exp_le_exp.mpr
  rw [log_div hp.ne' (mul_ne_zero (exp_pos 1).ne' hα.ne'),
    log_mul (exp_pos 1).ne' hα.ne', log_exp]
  nlinarith

lemma integrable_laplace_linear {η : ℝ} (hη : 0 < η) :
    IntegrableOn (fun t : ℝ => t * exp (-(η*t))) (Ioi 0) := by
  simpa only [rpow_one, neg_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := η)
      (by norm_num) (by norm_num) hη)

lemma integral_laplace_linear {η : ℝ} (hη : 0 < η) :
    (∫ t : ℝ in Ioi 0, t * exp (-(η*t))) = 1/η^2 := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := η) (by norm_num) hη
  have hG : Gamma (2:ℝ) = 1 := by
    have hg := Gamma_add_one (by norm_num : (1:ℝ)≠0)
    norm_num only [one_add_one_eq_two, Gamma_one, mul_one] at hg
    exact hg
  norm_num only [show (2:ℝ)-1=1 by norm_num, rpow_one, hG, mul_one, rpow_two] at h
  simpa only [div_pow, one_pow] using h

/-- A quantitative Laplace estimate retaining the sharp limiting constant 2e. -/
theorem laplace_source_bound {g : ℝ → ℝ} {b p α : ℝ}
    (hb : 0 < b) (hp : 0 < p) (hα : 0 < α) (hα2 : α < 2)
    (hg : ∀ t ∈ Ioi 0, 0 ≤ g t ∧ g t ≤ b*t) :
    (∫ t in Ioi 0, t * exp (-(2*t)) * (g t)^p) ≤
      (b*(p/(exp 1*α)))^p / (2-α)^2 := by
  let C := (b*(p/(exp 1*α)))^p
  have hη : 0 < 2-α := by linarith
  have hi : IntegrableOn (fun t => C * (t * exp (-((2-α)*t)))) (Ioi 0) :=
    (integrable_laplace_linear hη).const_mul C
  have hineq : ∀ t ∈ Ioi 0,
      t * exp (-(2*t)) * (g t)^p ≤ C * (t * exp (-((2-α)*t))) := by
    intro t ht
    change 0 < t at ht
    have hgpow := rpow_le_rpow (hg t ht).1 (hg t ht).2 hp.le
    rw [mul_rpow hb.le ht.le] at hgpow
    have hmax := rpow_mul_exp_neg_le ht hp hα
    have hexp : exp (-(2*t)) = exp (-(α*t)) * exp (-((2-α)*t)) := by
      rw [← exp_add]
      congr 1
      ring
    calc
      _ ≤ t*exp (-(2*t))*(b^p*t^p) := mul_le_mul_of_nonneg_left hgpow (by positivity)
      _ = (b^p)*(t^p*exp (-(α*t)))*(t*exp (-((2-α)*t))) := by rw [hexp]; ring
      _ ≤ (b^p)*(p/(exp 1*α))^p*(t*exp (-((2-α)*t))) := by gcongr
      _ = _ := by dsimp [C]; rw [mul_rpow hb.le (by positivity)]
  have h := integral_mono_of_nonneg (μ := volume.restrict (Ioi 0))
    (f := fun t => t * exp (-(2*t)) * (g t)^p)
    (g := fun t => C * (t * exp (-((2-α)*t))))
    (by filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        exact mul_nonneg (mul_nonneg (le_of_lt ht) (exp_pos _).le) (rpow_nonneg (hg t ht).1 p)) hi
    (by filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        exact hineq t ht)
  rw [integral_const_mul, integral_laplace_linear hη] at h
  convert! h using 1
  dsimp [C]
  ring

#print axioms radial_log_integral_to_laplace
#print axioms rpow_mul_exp_neg_le
#print axioms laplace_source_bound
end PlanarRadial


