import NonlinearPhysicalThirdDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
namespace RadialPower.Residual
open ProjectionCell

/-- The actual amplitude identities supply the full third-derivative
physical factors. In particular, the two extra normalized shift factors
p/B and q/A are retained rather than discarded in a uniform estimate. -/
theorem actual_physical_third_derivative_factors {p q : ℝ} (hp : 3<p) (hq : 3<q)
    (L z w : ℝ) :
    let A := amplitudeU p q L
    let B := amplitudeV p q L
    let δ := Real.exp (-L)
    δ^2*deriv (deriv (deriv (fun t : ℝ => (max t 0)^p))) ((B/p)*(p+z)) =
      (p*A/(q*B))*(p/B)^2*deriv (deriv (deriv (powerSource p))) z ∧
    δ^2*deriv (deriv (deriv (fun t : ℝ => (max t 0)^q))) ((A/q)*(q+w)) =
      (q*B/(p*A))*(q/A)^2*deriv (deriv (deriv (powerSource q))) w := by
  dsimp only
  obtain ⟨hA,hB,hbalU,hbalV⟩ := actual_amplitude_balances
    (show 1<p by linarith) (show 1<q by linarith) L
  have hp0 : 0<p := by linarith
  have hq0 : 0<q := by linarith
  have hδ : Real.exp (-L)≠0 := Real.exp_ne_zero _
  have heB : (amplitudeV p q L)^p=amplitudeU p q L/(q*(Real.exp (-L))^2) := by
    apply (eq_div_iff (mul_ne_zero hq0.ne' (pow_ne_zero 2 hδ))).mpr
    have hh := (div_eq_iff hA.ne').mp hbalU
    nlinarith
  have heA : (amplitudeU p q L)^q=amplitudeV p q L/(p*(Real.exp (-L))^2) := by
    apply (eq_div_iff (mul_ne_zero hp0.ne' (pow_ne_zero 2 hδ))).mpr
    have hh := (div_eq_iff hB.ne').mp hbalV
    nlinarith
  constructor
  · rw [scaled_cell_third_derivative hp hB,heB]
    field_simp
  · rw [scaled_cell_third_derivative hq hA,heA]
    field_simp

end RadialPower.Residual
