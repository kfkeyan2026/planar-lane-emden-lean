import PowerFarDerivativeBound
import PowerFarAbsorption
import PowerParameterThreshold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

def farJetCoefficient (N : ℕ) : ℝ :=
  (N.factorial:ℝ)*((2:ℝ)^N*(N.factorial:ℝ)^2*2^N*(N.factorial:ℝ)^2)^N

theorem farJetCoefficient_pos (N : ℕ) : 0 < farJetCoefficient N := by
  dsimp [farJetCoefficient]
  positivity

theorem far_raw_bound_factorization (N : ℕ) (R A K E : ℝ) :
    (N.factorial:ℝ)*E*
        ((2:ℝ)^N*((N.factorial:ℝ)^2*A^(N+1)*(2*K^2)^N)*
          ((N.factorial:ℝ)^2*R^(N+1)))^N =
    farJetCoefficient N*(E*A^(N*(N+1)))*R^(N*(N+1))*K^(2*N^2) := by
  dsimp [farJetCoefficient]
  simp only [mul_pow,pow_mul]
  ring_nf

theorem parameterPower_far_positive_jet_bound (N n : ℕ) {rho z zeta : ℝ}
    (hr : 0 < rho) (hr1 : rho ≤ 1) (hzeta : zeta ≤ 1)
    (hsmall : (N*(N+1):ℕ)*rho ≤ zeta)
    (ha : 0 < 1+rho*z) (hfar : 1+rho*z ≤ 1/2) (hn : n≤N) :
    ‖iteratedFDeriv ℝ n (fun q : ℝ×ℝ => parameterPower q.1 q.2) (rho,z)‖ ≤
      (farJetCoefficient N*2^(N*(N+1))*2^(3*N^2+N))*
        (1+|z|^(3*N^2+N))*Real.exp ((1-zeta)*z) := by
  let K := 1+|z|
  let m := N*(N+1)
  let M := 3*N^2+N
  have hK : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg z]
  have hrK : |rho|≤K := by rw [abs_of_pos hr]; exact hr1.trans hK
  have hzK : |z|≤K := by dsimp [K]; linarith
  have ha1 : 1+rho*z≤1 := by linarith
  have hb := parameterPower_far_raw_jet_bound N n (p := (rho,z)) hr hr1 ha ha1 hn hK hrK hzK
  rw [far_raw_bound_factorization] at hb
  have hrInv : rho⁻¹≤2*K := (far_inverse_parameter_bound hr hfar).trans (by gcongr)
  have hAbsorb := far_exponential_absorb m hr hzeta hsmall ha ha1
  have hM : m+2*N^2=M := by dsimp [m,M]; ring
  have hPoly : K^M ≤ (2:ℝ)^M*(1+|z|^M) := polynomial_one_add_abs_bound M z
  have hc := (farJetCoefficient_pos N).le
  calc
    _ ≤ farJetCoefficient N*(Real.exp (Real.log (1+rho*z)*rho⁻¹)*
        ((1+rho*z)⁻¹)^m)*(rho⁻¹)^m*K^(2*N^2) := hb
    _ ≤ farJetCoefficient N*Real.exp ((1-zeta)*z)*(2*K)^m*K^(2*N^2) := by
      gcongr
    _ = (farJetCoefficient N*2^m)*K^M*Real.exp ((1-zeta)*z) := by
      rw [mul_pow,← hM,pow_add]
      ring
    _ ≤ (farJetCoefficient N*2^m)*((2:ℝ)^M*(1+|z|^M))*Real.exp ((1-zeta)*z) := by gcongr
    _ = _ := by dsimp [m,M]; ring

theorem parameterPower_iteratedWithin_eq_of_positive (n : ℕ) {p : ℝ×ℝ}
    (hr : 0 < p.1) :
    iteratedFDerivWithin ℝ n (fun q : ℝ×ℝ => parameterPower q.1 q.2)
      {q | 0 ≤ q.1} p =
    iteratedFDeriv ℝ n (fun q : ℝ×ℝ => parameterPower q.1 q.2) p := by
  rw [← iteratedFDerivWithin_univ]
  exact iteratedFDerivWithin_congr_set (Filter.eventuallyEq_univ.mpr
    (continuous_fst.continuousAt.eventually (Ici_mem_nhds hr))) n

theorem parameterPower_far_uniform_bound (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≤ N, ∀ rho z zeta : ℝ,
      0 < rho → rho ≤ 1 → zeta ≤ 1 → (N*(N+1):ℕ)*rho ≤ zeta →
      (N:ℝ) < 1/rho → 1+rho*z ≤ 1/2 →
      ‖iteratedFDerivWithin ℝ n (fun q : ℝ×ℝ => parameterPower q.1 q.2)
        {q | 0 ≤ q.1} (rho,z)‖ ≤
      C*(1+|z|^(3*N^2+N))*Real.exp ((1-zeta)*z) := by
  refine ⟨farJetCoefficient N*2^(N*(N+1))*2^(3*N^2+N),by
    have := farJetCoefficient_pos N; positivity,?_⟩
  intro n hn rho z zeta hr hr1 hzeta hsmall horder hfar
  rw [parameterPower_iteratedWithin_eq_of_positive n hr]
  rcases lt_trichotomy (1+rho*z) 0 with ha | ha | ha
  · rw [parameterPower_iteratedFDeriv_negative n hr ha,norm_zero]
    have := (farJetCoefficient_pos N).le
    positivity
  · rw [parameterPower_iteratedFDeriv_threshold n hr
      ((show (n:ℝ)≤N by exact_mod_cast hn).trans_lt horder) ha,norm_zero]
    have := (farJetCoefficient_pos N).le
    positivity
  · exact parameterPower_far_positive_jet_bound N n hr hr1 hzeta hsmall ha hfar hn

end RadialPower

#print axioms RadialPower.parameterPower_far_uniform_bound
