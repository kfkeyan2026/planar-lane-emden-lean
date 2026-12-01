import LeastEnergyLpGateaux
import GreenQuotientInfimum

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace PlanarPDE.LeastEnergy

theorem lp_integral_abs_rpow_eq_norm
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p : ℝ} (hp : 0 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (f : Lp ℝ (ENNReal.ofReal p) μ) :
    (∫x, |f x|^p ∂μ) = ‖f‖^p := by
  have hI : 0 ≤ ∫x,|f x|^p ∂μ := integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _)
  have hn : ‖f‖ = (∫x,|f x|^p ∂μ)^(1/p) := by
    rw [Lp.norm_def,(Lp.memLp f).eLpNorm_eq_integral_rpow_norm
      (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_ofReal hp.le,Real.norm_eq_abs]
    rw [ENNReal.toReal_ofReal (by positivity)]
    simp only [one_div]
  rw [hn,←Real.rpow_mul hI]
  simp only [one_div_mul_cancel hp.ne',Real.rpow_one]

theorem hasDerivAt_lp_norm_rpow_line
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (f h : Lp ℝ (ENNReal.ofReal p) μ) :
    HasDerivAt (fun t : ℝ => ‖f+t • h‖^p)
      (∫x,(p*|f x|^(p-2)*f x)*h x ∂μ) 0 := by
  have he : (fun t : ℝ => ‖f+t • h‖^p) =
      (fun t : ℝ => ∫x,|f x+t*h x|^p ∂μ) := by
    funext t
    rw [←lp_integral_abs_rpow_eq_norm μ (zero_lt_one.trans hp)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f (t • h),Lp.coeFn_smul t h] with x ha hs
    simp only [ha,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul]
  rw [he]
  exact (hasDerivAt_integral_abs_rpow_line μ hp (Lp.memLp f) (Lp.memLp h)).2

theorem nonnegative_power_derivative_factor {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) :
    |x|^(p-2)*x = x^(p-1) := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · simp only [abs_zero,mul_zero,Real.zero_rpow (sub_pos.mpr hp).ne']
  · rw [abs_of_pos hx]
    calc
      x^(p-2)*x = x^(p-2)*x^1 := by rw [Real.rpow_one]
      _ = x^((p-2)+1) := (Real.rpow_add hx _ _).symm
      _ = x^(p-1) := by congr 1; ring

theorem hasDerivAt_lp_norm_rpow_nonnegative_line
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (f h : Lp ℝ (ENNReal.ofReal p) μ)
    (hf : ∀ᵐx∂μ,0 ≤ f x) :
    HasDerivAt (fun t : ℝ => ‖f+t • h‖^p)
      (p*(∫x,f x^(p-1)*h x ∂μ)) 0 := by
  convert hasDerivAt_lp_norm_rpow_line μ hp f h using 1
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  rw [←nonnegative_power_derivative_factor hp hx]
  ring

end PlanarPDE.LeastEnergy
