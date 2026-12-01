import PowerNearCalculus
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem norm_iteratedFDeriv_inv (n : ℕ) {a : ℝ} (ha : 0<a) :
    ‖iteratedFDeriv ℝ n (fun t : ℝ => t⁻¹) a‖ = (n.factorial:ℝ)*(a⁻¹)^(n+1) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_eq_iterate,iter_deriv_inv]
  have hz : (-1-(n:ℤ)) = -((n+1:ℕ):ℤ) := by omega
  rw [hz,zpow_neg,zpow_natCast]
  simp [norm_mul,norm_pow,abs_of_pos ha,inv_pow]

theorem norm_iteratedFDeriv_log_succ (n : ℕ) {a : ℝ} (ha : 0<a) :
    ‖iteratedFDeriv ℝ (n+1) Real.log a‖ = (n.factorial:ℝ)*(a⁻¹)^(n+1) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ',Real.deriv_log']
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact norm_iteratedFDeriv_inv n ha

theorem norm_iteratedFDeriv_inv_le (N n : ℕ) {a : ℝ}
    (ha : 0<a) (ha1 : a≤1) (hn : n≤N) :
    ‖iteratedFDeriv ℝ n (fun t : ℝ => t⁻¹) a‖ ≤
      (N.factorial:ℝ)*(a⁻¹)^(N+1) := by
  rw [norm_iteratedFDeriv_inv n ha]
  apply mul_le_mul
  · exact_mod_cast Nat.factorial_le hn
  · exact pow_le_pow_right₀ ((one_le_inv₀ ha).mpr ha1) (by omega)
  · positivity
  · positivity

theorem norm_iteratedFDeriv_log_le (N n : ℕ) {a : ℝ}
    (ha : 0<a) (ha1 : a≤1) (hn : n≤N) :
    ‖iteratedFDeriv ℝ n Real.log a‖ ≤
      (N.factorial:ℝ)*(a⁻¹)^(N+1) := by
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_zero,Real.norm_eq_abs]
    have hl : |Real.log a| ≤ a⁻¹ := by
      have h := (Real.abs_log_mul_self_rpow_lt a 1 ha ha1 (by norm_num)).le
      have hh : |Real.log a| * a≤1 := by simpa [abs_mul,abs_of_pos ha] using h
      simpa [one_div] using (le_div_iff₀ ha).mpr hh
    have hf : (1:ℝ)≤N.factorial := by exact_mod_cast Nat.factorial_pos N
    have hp : a⁻¹ ≤ (a⁻¹)^(N+1) := by
      simpa using pow_le_pow_right₀ ((one_le_inv₀ ha).mpr ha1) (show 1≤N+1 by omega)
    exact hl.trans (hp.trans (le_mul_of_one_le_left (by positivity) hf))
  | succ k =>
    rw [norm_iteratedFDeriv_log_succ k ha]
    apply mul_le_mul
    · exact_mod_cast Nat.factorial_le (show k≤N by omega)
    · exact pow_le_pow_right₀ ((one_le_inv₀ ha).mpr ha1) (by omega)
    · positivity
    · positivity

end RadialPower

#print axioms RadialPower.norm_iteratedFDeriv_inv_le
#print axioms RadialPower.norm_iteratedFDeriv_log_le

