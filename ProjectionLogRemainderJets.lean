import ProjectionActualRadialRegularity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace RadialPower.ProjectionTail

def logTailRemainder (w : ℝ → ℝ) (a c : ℝ) (r : ℝ) : ℝ :=
  w r + a * Real.log r - c

theorem log_derivative_jets {r : ℝ} (hr : 0 < r) :
    deriv Real.log r = r⁻¹ ∧
    deriv (deriv Real.log) r = -(r ^ 2)⁻¹ ∧
    deriv (deriv (deriv Real.log)) r = 2 / r ^ 3 := by
  have hlog : deriv Real.log = fun x : ℝ => x⁻¹ :=
    funext Real.deriv_log
  have hinv : deriv (fun x : ℝ => x⁻¹) =
      fun x : ℝ => -(x ^ 2)⁻¹ :=
    funext (fun x => deriv_inv (x := x))
  have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    convert! (hasDerivAt_pow 2 r) using 1
    norm_num
  have hthird :
      HasDerivAt (fun x : ℝ => -(x ^ 2)⁻¹) (2 / r ^ 3) r := by
    convert! (hpow.inv (pow_ne_zero 2 hr.ne')).neg using 1
    field_simp [hr.ne']
  refine ⟨Real.deriv_log r, ?_, ?_⟩
  · rw [hlog]
    exact deriv_inv
  · rw [hlog, hinv]
    exact hthird.deriv

theorem logTailRemainder_jet_identities {w : ℝ → ℝ} {a c r : ℝ}
    (hr : 0 < r) (hw : ContDiffAt ℝ 3 w r) :
    ContDiffAt ℝ 3 (logTailRemainder w a c) r ∧
    deriv (logTailRemainder w a c) r = deriv w r + a / r ∧
    deriv (deriv (logTailRemainder w a c)) r =
      deriv (deriv w) r - a / r ^ 2 ∧
    deriv (deriv (deriv (logTailRemainder w a c))) r =
      deriv (deriv (deriv w)) r + 2 * a / r ^ 3 := by
  have hl : ContDiffAt ℝ 3 Real.log r :=
    Real.contDiffAt_log.mpr hr.ne'
  have hj := log_derivative_jets hr
  have he (n : ℕ) (hn : n ≤ 3) :
      iteratedDeriv n (logTailRemainder w a c) r =
        iteratedDeriv n w r +
          a * iteratedDeriv n Real.log r -
          iteratedDeriv n (fun _ : ℝ => c) r := by
    have hwn : ContDiffAt ℝ n w r := hw.of_le (by exact_mod_cast hn)
    have hln : ContDiffAt ℝ n Real.log r := hl.of_le (by exact_mod_cast hn)
    have hmul : ContDiffAt ℝ n (fun t => a * Real.log t) r :=
      contDiffAt_const.mul hln
    unfold logTailRemainder
    rw [iteratedDeriv_fun_sub (hwn.add hmul) contDiffAt_const]
    rw [iteratedDeriv_fun_add hwn hmul]
    rw [iteratedDeriv_const_mul a hln]
  have hmul : ContDiffAt ℝ 3 (fun t => a * Real.log t) r :=
    contDiffAt_const.mul hl
  refine ⟨(hw.add hmul).sub contDiffAt_const, ?_, ?_, ?_⟩
  · have h := he 1 (by norm_num)
    simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h
    rw [hj.1] at h
    simpa [div_eq_mul_inv] using h
  · have h := he 2 (by norm_num)
    simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h
    rw [hj.2.1] at h
    simpa [div_eq_mul_inv, sub_eq_add_neg] using h
  · have h := he 3 (by norm_num)
    simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h
    rw [hj.2.2] at h
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h

theorem logTailRemainder_jets_bound {w : ℝ → ℝ} {a c r m C : ℝ}
    (hr : 0 < r) (hw : ContDiffAt ℝ 3 w r)
    (h0 : |w r + a * Real.log r - c| ≤ C * r ^ (2 - m))
    (h1 : |deriv w r + a / r| ≤ C * r ^ (1 - m))
    (h2 : |deriv (deriv w) r - a / r ^ 2| ≤ C * r ^ (-m))
    (h3 : |deriv (deriv (deriv w)) r + 2 * a / r ^ 3| ≤
      C * r ^ (-m - 1)) :
    ContDiffAt ℝ 3 (logTailRemainder w a c) r ∧
    ∀ n ≤ 3, |iteratedDeriv n (logTailRemainder w a c) r| ≤
      C * r ^ (2 - m - (n : ℝ)) := by
  obtain ⟨hsmooth, hj1, hj2, hj3⟩ :=
    logTailRemainder_jet_identities hr hw
  refine ⟨hsmooth, ?_⟩
  intro n hn
  interval_cases n
  · simpa [logTailRemainder, iteratedDeriv_zero] using h0
  · have hexp : (2 : ℝ) - m - 1 = 1 - m := by ring
    simpa [iteratedDeriv_succ, iteratedDeriv_zero, hj1, hexp] using h1
  · have hexp : (2 : ℝ) - m - 2 = -m := by ring
    simpa [iteratedDeriv_succ, iteratedDeriv_zero, hj2, hexp] using h2
  · have hexp : (2 : ℝ) - m - 3 = -m - 1 := by ring
    simpa [iteratedDeriv_succ, iteratedDeriv_zero, hj3, hexp] using h3

end RadialPower.ProjectionTail

#print axioms RadialPower.ProjectionTail.log_derivative_jets
#print axioms RadialPower.ProjectionTail.logTailRemainder_jet_identities
#print axioms RadialPower.ProjectionTail.logTailRemainder_jets_bound
