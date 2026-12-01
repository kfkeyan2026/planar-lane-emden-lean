import GreenQuotientYoungPointwise
import Mathlib.MeasureTheory.Group.LIntegral

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace PlanarPDE.GreenQuotient
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem young_convolution_lintegral {f g : E → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    {r h s : ℝ} (hr : 0 < r) (hh : 0 < h) (hs : 1 < s)
    (hrs : r < s) (hhs : h < s) (hexp : 1+1/s = 1/r+1/h) :
    (∫⁻ x, (∫⁻ y, f y*g (x-y))^s) ≤
      (∫⁻ y, (f y)^r)^(s/r) * (∫⁻ y, (g y)^h)^(s/h) := by
  let A := ∫⁻ y, (f y)^r
  let B := ∫⁻ y, (g y)^h
  have ha : 0 ≤ s/r-1 := by
    rw [sub_nonneg, le_div_iff₀ hr]
    simpa using hrs.le
  have hb : 0 ≤ s/h-1 := by
    rw [sub_nonneg, le_div_iff₀ hh]
    simpa using hhs.le
  have hpoint (x : E) : (∫⁻ y, f y*g (x-y))^s ≤
      (∫⁻ y, (f y)^r*(g (x-y))^h) * A^(s/r-1) * B^(s/h-1) := by
    have hgm : Measurable (fun y : E => g (x-y)) := by fun_prop
    have ht := young_pointwise_lintegral (μ := volume) hf.aemeasurable
      hgm.aemeasurable hr hh hs hrs hhs hexp
    rw [lintegral_sub_left_eq_self (fun y => (g y)^h) x] at ht
    exact ht
  have hdouble : (∫⁻ x, ∫⁻ y, (f y)^r*(g (x-y))^h) = A*B := by
    rw [lintegral_lintegral_swap (by fun_prop)]
    have hx (y : E) : (∫⁻ x, (f y)^r*(g (x-y))^h) = (f y)^r*B := by
      rw [lintegral_const_mul'' _ (by fun_prop),
        lintegral_sub_right_eq_self (fun x => (g x)^h) y]
    simp_rw [hx]
    exact lintegral_mul_const'' B (hf.pow_const r).aemeasurable
  have hpow (C : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t-1) : C*C^(t-1) = C^t := by
    calc
      _ = C^(1:ℝ)*C^(t-1) := by rw [ENNReal.rpow_one]
      _ = C^(1+(t-1)) := (ENNReal.rpow_add_of_nonneg 1 (t-1) (by norm_num) ht).symm
      _ = C^t := by congr 1; ring
  calc
    _ ≤ ∫⁻ x, (∫⁻ y, (f y)^r*(g (x-y))^h) * A^(s/r-1) * B^(s/h-1) :=
      lintegral_mono hpoint
    _ = (∫⁻ x, ∫⁻ y, (f y)^r*(g (x-y))^h) * A^(s/r-1) * B^(s/h-1) := by
      rw [lintegral_mul_const'' _ (by fun_prop), lintegral_mul_const'' _ (by fun_prop)]
    _ = (A*A^(s/r-1))*(B*B^(s/h-1)) := by rw [hdouble]; ac_rfl
    _ = _ := by rw [hpow A ha, hpow B hb]

theorem young_convolution_lintegral_root {f g : E → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    {r h s : ℝ} (hr : 0 < r) (hh : 0 < h) (hs : 1 < s)
    (hrs : r < s) (hhs : h < s) (hexp : 1+1/s = 1/r+1/h) :
    (∫⁻ x, (∫⁻ y, f y*g (x-y))^s)^(1/s) ≤
      (∫⁻ y, (f y)^r)^(1/r) * (∫⁻ y, (g y)^h)^(1/h) := by
  have hs0 : 0 < s := by linarith
  have he1 : (s/r)*(1/s) = 1/r := by field_simp
  have he2 : (s/h)*(1/s) = 1/h := by field_simp
  have ht := ENNReal.rpow_le_rpow
    (young_convolution_lintegral hf hg hr hh hs hrs hhs hexp)
    (by positivity : 0 ≤ 1/s)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1/s),
    ← ENNReal.rpow_mul, he1, he2] using ht

end PlanarPDE.GreenQuotient
