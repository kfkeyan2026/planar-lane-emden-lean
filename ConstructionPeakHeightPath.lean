import ReducedActualFamilyData
import CentersActualScaleAmplitude

set_option autoImplicit false

namespace RadialPower.ReducedEquations

open Filter Set
open scoped Topology

theorem peak_height_path_limit {p k f g : Nat → Real} {kstar C : Real}
    (hp : Tendsto p atTop atTop)
    (hk : Tendsto k atTop (nhds kstar))
    (hkstar : 0 < kstar)
    (herr : ∀ᶠ n in atTop,
      |f n - Real.exp (1 / (1 + k n))| +
          |g n - Real.exp (k n / (1 + k n))| ≤
        C * (1 + Real.log (p n)) / (p n)) :
    Tendsto f atTop (nhds (Real.exp (1 / (1 + kstar)))) ∧
      Tendsto g atTop (nhds (Real.exp (kstar / (1 + kstar)))) := by
  have hne : (1 : Real) + kstar ≠ 0 := by
    positivity
  have hden : Tendsto (fun n => (1 : Real) + k n) atTop
      (nhds (1 + kstar)) :=
    tendsto_const_nhds.add hk
  have hquot₁ : Tendsto (fun n => (1 : Real) / (1 + k n)) atTop
      (nhds (1 / (1 + kstar))) :=
    tendsto_const_nhds.div hden hne
  have hquot₂ : Tendsto (fun n => k n / (1 + k n)) atTop
      (nhds (kstar / (1 + kstar))) :=
    hk.div hden hne
  have hcoeff₁ : Tendsto (fun n => Real.exp (1 / (1 + k n))) atTop
      (nhds (Real.exp (1 / (1 + kstar)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hquot₁
  have hcoeff₂ : Tendsto (fun n => Real.exp (k n / (1 + k n))) atTop
      (nhds (Real.exp (kstar / (1 + kstar)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hquot₂
  have hscale : Tendsto
      (fun n => (1 + Real.log (p n)) / p n) atTop (nhds (0 : Real)) :=
    RadialPower.ProjectedLinear.logarithmic_error_scale_tendsto.comp hp
  have hrate : Tendsto
      (fun n => C * ((1 + Real.log (p n)) / p n)) atTop
      (nhds (0 : Real)) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hscale
  have hferr : Tendsto
      (fun n => f n - Real.exp (1 / (1 + k n))) atTop
      (nhds (0 : Real)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hsmall := Metric.tendsto_nhds.mp hrate ε hε
    filter_upwards [herr, hsmall] with n hn hs
    simp only [Real.dist_eq, sub_zero] at hs ⊢
    have hbound :
        |f n - Real.exp (1 / (1 + k n))| +
            |g n - Real.exp (k n / (1 + k n))| ≤
          C * ((1 + Real.log (p n)) / p n) := by
      simpa only [mul_div_assoc] using hn
    calc
      |f n - Real.exp (1 / (1 + k n))| ≤
          |f n - Real.exp (1 / (1 + k n))| +
            |g n - Real.exp (k n / (1 + k n))| :=
        le_add_of_nonneg_right (abs_nonneg _)
      _ ≤ C * ((1 + Real.log (p n)) / p n) := hbound
      _ ≤ |C * ((1 + Real.log (p n)) / p n)| := le_abs_self _
      _ < ε := hs
  have hgerr : Tendsto
      (fun n => g n - Real.exp (k n / (1 + k n))) atTop
      (nhds (0 : Real)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hsmall := Metric.tendsto_nhds.mp hrate ε hε
    filter_upwards [herr, hsmall] with n hn hs
    simp only [Real.dist_eq, sub_zero] at hs ⊢
    have hbound :
        |f n - Real.exp (1 / (1 + k n))| +
            |g n - Real.exp (k n / (1 + k n))| ≤
          C * ((1 + Real.log (p n)) / p n) := by
      simpa only [mul_div_assoc] using hn
    calc
      |g n - Real.exp (k n / (1 + k n))| ≤
          |f n - Real.exp (1 / (1 + k n))| +
            |g n - Real.exp (k n / (1 + k n))| :=
        le_add_of_nonneg_left (abs_nonneg _)
      _ ≤ C * ((1 + Real.log (p n)) / p n) := hbound
      _ ≤ |C * ((1 + Real.log (p n)) / p n)| := le_abs_self _
      _ < ε := hs
  constructor
  · simpa only [sub_add_cancel, zero_add] using hferr.add hcoeff₁
  · simpa only [sub_add_cancel, zero_add] using hgerr.add hcoeff₂

end RadialPower.ReducedEquations
