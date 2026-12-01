import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarPDE.GreenQuotient

/-- The monotone, genuine Stirling sequence gives an upper estimate for
every positive integer, with the exact n log n - n leading terms. -/
theorem log_factorial_upper {n : ℕ} (hn : n ≠ 0) :
    Real.log (n.factorial : ℝ) ≤
      (n:ℝ)*Real.log n-n+1+Real.log n/2 := by
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hmono : Real.log (Stirling.stirlingSeq n) ≤ Real.log (Stirling.stirlingSeq 1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simpa only [Function.comp_apply,Nat.succ_eq_add_one,zero_add] using
      Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  have hone : Real.log (Stirling.stirlingSeq 1) = 1-Real.log 2/2 := by
    rw [Stirling.stirlingSeq_one,Real.log_div (Real.exp_pos 1).ne'
      (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne',Real.log_exp,Real.log_sqrt]
    norm_num
  rw [Stirling.log_stirlingSeq_formula,hone,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hn0.ne',
    Real.log_div hn0.ne' (Real.exp_pos 1).ne',Real.log_exp] at hmono
  linarith

/-- Rounding up an actual real Gamma argument and using its proved
monotonicity is enough for the required uniform logarithmic remainder.
No real-variable Stirling estimate is postulated. -/
theorem log_gamma_upper {h : ℝ} (hh : (3:ℝ)/2 ≤ h) :
    Real.log (Real.Gamma (h+1)) ≤ h*Real.log h-h+4*(1+Real.log h) := by
  have hh0 : 0 < h := by linarith
  have hh1 : 1 ≤ h := by linarith
  let n := Nat.ceil h
  have hhn : h ≤ (n:ℝ) := Nat.le_ceil h
  have hnh : (n:ℝ) < h+1 := Nat.ceil_lt_add_one hh0.le
  have hn0 : (0:ℝ) < n := hh0.trans_le hhn
  have hn : n ≠ 0 := Nat.cast_ne_zero.mp hn0.ne'
  have hleft : h+1 ∈ Ici (2:ℝ) := by change 2 ≤ h+1; linarith
  have hright : (n:ℝ)+1 ∈ Ici (2:ℝ) := by change 2 ≤ (n:ℝ)+1; linarith
  have hg : Real.Gamma (h+1) ≤ Real.Gamma ((n:ℝ)+1) :=
    Real.Gamma_strictMonoOn_Ici.monotoneOn hleft hright (by linarith)
  rw [Real.Gamma_nat_eq_factorial] at hg
  have hglog := Real.log_le_log (Real.Gamma_pos_of_pos (by linarith : 0 < h+1)) hg
  have hnlog := log_factorial_upper hn
  have hlogh : 0 ≤ Real.log h := Real.log_nonneg hh1
  have hlogn : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (hh1.trans hhn)
  have hlogquot := Real.log_le_sub_one_of_pos (div_pos hn0 hh0)
  rw [Real.log_div hn0.ne' hh0.ne'] at hlogquot
  have hmult := mul_le_mul_of_nonneg_left hlogquot hh0.le
  have hlogdiff : h*Real.log (n:ℝ)-h*Real.log h ≤ (n:ℝ)-h := by
    calc
      _ ≤ h*((n:ℝ)/h-1) := by nlinarith only [hmult]
      _ = _ := by field_simp
  have hstep : ((n:ℝ)-h)*Real.log (n:ℝ) ≤ Real.log (n:ℝ) := by
    have he := mul_le_mul_of_nonneg_right (show (n:ℝ)-h ≤ 1 by linarith) hlogn
    simpa only [one_mul] using he
  have hmain : (n:ℝ)*Real.log n-n ≤ h*Real.log h-h+Real.log n := by
    nlinarith only [hlogdiff,hstep]
  have hlognupper : Real.log (n:ℝ) ≤ Real.log 2+Real.log h := by
    have he := Real.log_le_log hn0 (show (n:ℝ) ≤ 2*h by linarith)
    rwa [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hh0.ne'] at he
  have hlog2 : Real.log 2 ≤ 1 := by
    have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at he
    exact he
  linarith

end PlanarPDE.GreenQuotient
