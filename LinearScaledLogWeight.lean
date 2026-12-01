import FiniteExpansionUniformFamily

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open PlanarRadial

namespace RadialPower.ProjectedLinear

theorem scaled_radial_log_weight_bound {p lam ell E R r : ℝ}
    (hp : 1 ≤ p) (hlam : lam ≤ 1/2) (hE : 0 ≤ E)
    (hell : |ell| ≤ E) (hr : 0 ≤ r) (hR : r ≤ R) :
    radialLogWeight ((Real.exp (-(p*lam+ell)))⁻¹*r) ≤
      (3/2+E+Real.log (2+|R|))*p := by
  change 1 + Real.log (2 + (Real.exp (-(p * lam + ell)))⁻¹ * r) ≤
    (3 / 2 + E + Real.log (2 + |R|)) * p
  rw [Real.exp_neg, inv_inv]
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp
  have hell' : ell ≤ E := (le_abs_self ell).trans hell
  have hexp : Real.exp (p * lam + ell) ≤ Real.exp (p / 2 + E) := by
    apply Real.exp_le_exp.mpr
    have hmul : 0 ≤ p * (1 / 2 - lam) :=
      mul_nonneg hp0 (sub_nonneg.mpr hlam)
    nlinarith
  have hone : 1 ≤ Real.exp (p / 2 + E) := by
    calc
      1 = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (p / 2 + E) := Real.exp_le_exp.mpr (by positivity)
  have hrabs : r ≤ |R| := hR.trans (le_abs_self R)
  have hscale :
      2 + Real.exp (p * lam + ell) * r ≤
        (2 + |R|) * Real.exp (p / 2 + E) := by
    have hfirst := mul_le_mul_of_nonneg_right hexp hr
    have hsecond := mul_le_mul_of_nonneg_left hrabs
      (le_of_lt (Real.exp_pos (p / 2 + E)))
    nlinarith
  have hpos : 0 < 2 + Real.exp (p * lam + ell) * r := by
    have hmul : 0 ≤ Real.exp (p * lam + ell) * r :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) hr
    linarith
  have hbase : 0 < 2 + |R| := by
    positivity
  have hlog :
      Real.log (2 + Real.exp (p * lam + ell) * r) ≤
        Real.log (2 + |R|) + (p / 2 + E) := by
    calc
      Real.log (2 + Real.exp (p * lam + ell) * r) ≤
          Real.log ((2 + |R|) * Real.exp (p / 2 + E)) :=
        Real.log_le_log hpos hscale
      _ = Real.log (2 + |R|) + (p / 2 + E) := by
        rw [Real.log_mul (ne_of_gt hbase) (Real.exp_ne_zero _),
          Real.log_exp]
  have hlog0 : 0 ≤ Real.log (2 + |R|) := by
    apply Real.log_nonneg
    have habs := abs_nonneg R
    linarith
  have hcoef : 0 ≤ 1 + E + Real.log (2 + |R|) := by
    linarith
  have hmul :
      0 ≤ (1 + E + Real.log (2 + |R|)) * (p - 1) :=
    mul_nonneg hcoef (sub_nonneg.mpr hp)
  nlinarith

end RadialPower.ProjectedLinear
