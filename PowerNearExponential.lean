import PowerNearLogExponent
import PowerParameterZeroSmooth

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem norm_iteratedFDeriv_real_exp (n : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ n Real.exp x‖ = Real.exp x := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have he : iteratedDeriv n Real.exp = Real.exp := by
    simpa only [one_mul, one_pow] using iteratedDeriv_exp_const_mul n 1
  rw [he, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem near_exponential_jet_bound (N : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n ≤ N, ∀ p : ℝ×ℝ,
      |p.1| ≤ 1 → p.1*p.2 ∈ Icc (-1/2:ℝ) (1/2) →
      ‖iteratedFDeriv ℝ n parameterPowerExtension p‖ ≤
        B * (1+|p.2|)^(N*(2*N+1)) * Real.exp (powerLogExponent p) := by
  obtain ⟨C, hC, hc⟩ := logQuotient_compact_jet_bound N
  let A : ℝ := 2^N * N.factorial * C * 2^N
  have hfact : (1:ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hpow : (1:ℝ) ≤ 2^N := one_le_pow₀ (by norm_num)
  have hA : 1 ≤ A := by
    dsimp [A]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hpow hfact) hC) hpow
  refine ⟨N.factorial*A^N, one_le_mul_of_one_le_of_one_le hfact (one_le_pow₀ hA), ?_⟩
  intro n hn p hp ht
  let K := 1+|p.2|
  have hK : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg p.2]
  have hk0 : 0 ≤ K := by linarith
  have hkp : |p.1| ≤ K := hp.trans hK
  have hkq : |p.2| ≤ K := by dsimp [K]; linarith
  let D := A*K^(2*N+1)
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hK)
  have hd : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i powerLogExponent p‖ ≤ D^i := by
    intro i hi hin
    have hb := near_log_exponent_jet_bound (hin.trans hn) hC hc p hK hkp hkq ht
    exact hb.trans (le_self_pow₀ hD1 (by omega))
  have hb := norm_iteratedFDeriv_comp_at_le
    (powerLogExponent_analytic (by linarith [ht.1])).contDiffAt
    Real.contDiff_exp.contDiffAt
    (fun i (_ : i ≤ n) => (norm_iteratedFDeriv_real_exp i _).le) hd
  change ‖iteratedFDeriv ℝ n parameterPowerExtension p‖ ≤ _ at hb
  calc
    _ ≤ n.factorial * Real.exp (powerLogExponent p) * D^n := hb
    _ ≤ N.factorial * Real.exp (powerLogExponent p) * D^N := by
      gcongr
    _ = (N.factorial*A^N) * (1+|p.2|)^(N*(2*N+1)) *
        Real.exp (powerLogExponent p) := by
      dsimp [D, K]
      rw [mul_pow, ← pow_mul]
      rw [Nat.mul_comm (2*N+1) N]
      ring

end RadialPower

#print axioms RadialPower.norm_iteratedFDeriv_real_exp
#print axioms RadialPower.near_exponential_jet_bound
