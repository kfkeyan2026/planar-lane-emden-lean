import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Real-variable estimates for the comparable-exponent peak argument.
The mathematical inputs correspond to Steps 3--6 of Kamburov--Sirakov,
arXiv:2205.02587v3, Section 2.2. Here the crude root bounds are replaced by
logarithmic inequalities, with all constants selected before the exponents. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace PlanarArxiv.KSPeakAlgebra

theorem log_mass_inequality {B p q M N : ℝ} (hB : 0<B) (hq : 0<q)
    (hM : 0<M) (hN : 0<N) (h : M^(q+1) ≤ B*q*N^p) :
    (q+1)*Real.log M ≤ Real.log B+Real.log q+p*Real.log N := by
  have hh := Real.log_le_log (Real.rpow_pos_of_pos hM _) h
  rwa [Real.log_rpow hM,Real.log_mul (mul_pos hB hq).ne' (Real.rpow_pos_of_pos hN p).ne',
    Real.log_mul hB.ne' hq.ne',Real.log_rpow hN] at hh

/-- The logarithmic cost of the prefactor Bq has a uniform linear budget. -/
theorem logarithmic_prefactor_budget (B : ℝ) {q : ℝ} (hq : 2 ≤ q) :
    Real.log B+Real.log q ≤ (|Real.log B|+1)*(q+1) := by
  have hp : 0<q := by linarith
  have hl := Real.log_le_sub_one_of_pos hp
  have ha := le_abs_self (Real.log B)
  have hmul := mul_nonneg (abs_nonneg (Real.log B)) hp.le
  nlinarith only [hl,ha,hmul,hq]

/-- If one logarithmic peak is below a fixed threshold, comparability
and the true source-mass inequality bound the other logarithmic peak. -/
theorem log_peak_bound_of_partner {B K p q x y T : ℝ}
    (hK : 1 ≤ K) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ≤ K*q)
    (hT : 0 ≤ T) (hy : y ≤ T)
    (hmass : (q+1)*x ≤ Real.log B+Real.log q+p*y) :
    x ≤ (|Real.log B|+1)+K*T := by
  have hbudget := logarithmic_prefactor_budget B hq
  have hpy := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ p)
  have hpT := mul_le_mul_of_nonneg_right hpq hT
  have hstep : p*y ≤ K*(q+1)*T := by
    have hKT : 0 ≤ K*T := mul_nonneg (by linarith) hT
    nlinarith only [hpy,hpT,hKT]
  apply (mul_le_mul_iff_right₀ (by linarith : 0<q+1)).mp
  nlinarith only [hmass,hbudget,hstep]

/-- A large logarithmic peak forces the logarithm in the opposite Green
formula to retain at least one quarter of the full nonlinear exponent. -/
theorem cross_logarithm_lower {B d p q x y : ℝ}
    (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hx : 2*(|Real.log B|+|Real.log d|) ≤ x)
    (hmass : (p+1)*y ≤ Real.log B+Real.log p+q*x) :
    q/4*x ≤ Real.log d+Real.log p+q*x-y := by
  have hp0 : 0<p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hlp : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hx0 : 0 ≤ x := by nlinarith [abs_nonneg (Real.log B),abs_nonneg (Real.log d)]
  have hqx : 0 ≤ q*x := mul_nonneg (by linarith) hx0
  have hfirst : q*x ≤ (p+1)*(q*x/2) := by
    have hh := mul_nonneg (show 0 ≤ p-1 by linarith) hqx
    nlinarith only [hh]
  have hsecond : Real.log p ≤ (p+1)*Real.log p := by
    nlinarith only [mul_nonneg hp0.le hlp]
  have hthird : Real.log B ≤ (p+1)*|Real.log B| := by
    have hh := mul_nonneg hp0.le (abs_nonneg (Real.log B))
    nlinarith only [le_abs_self (Real.log B),hh]
  have hy : y ≤ q*x/2+Real.log p+|Real.log B| := by
    apply (mul_le_mul_iff_right₀ (by linarith : 0<p+1)).mp
    nlinarith only [hmass,hfirst,hsecond,hthird]
  have hqxlower : 4*(|Real.log B|+|Real.log d|) ≤ q*x := by
    have hh := mul_nonneg (show 0 ≤ q-2 by linarith) hx0
    nlinarith only [hh,hx]
  nlinarith only [hy,hqxlower,neg_abs_le (Real.log d)]

theorem log_cross_power_identity {d p M N q : ℝ} (hd : 0<d) (hp : 0<p)
    (hM : 0<M) (hN : 0<N) :
    Real.log (d*p*M^q/N)=Real.log d+Real.log p+q*Real.log M-Real.log N := by
  rw [Real.log_div (mul_pos (mul_pos hd hp) (Real.rpow_pos_of_pos hM q)).ne' hN.ne',
    Real.log_mul (mul_pos hd hp).ne' (Real.rpow_pos_of_pos hM q).ne',
    Real.log_mul hd.ne' hp.ne',Real.log_rpow hM]

end PlanarArxiv.KSPeakAlgebra
