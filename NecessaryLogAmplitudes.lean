import ProjectionAmplitudes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open scoped Topology

namespace RadialPower.LocalDefects

open ProjectionCell

theorem exact_log_amplitudes {p q δ A B : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hδ : 0 < δ)
    (hA : 0 < A) (hB : 0 < B)
    (hU : δ^2*q*B^p/A = 1)
    (hV : δ^2*p*A^q/B = 1) :
    Real.log A =
      (2*(p+1)*Real.log (1/δ)-p*Real.log p-Real.log q)/(p*q-1) ∧
    Real.log B =
      (2*(q+1)*Real.log (1/δ)-q*Real.log q-Real.log p)/(p*q-1) := by
  have hd : 0 < p*q-1 := by
    nlinarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hq)]
  have hlogδ : Real.log (1/δ) = -Real.log δ := by
    rw [one_div, Real.log_inv]
  have h₁ := congrArg Real.log hU
  have h₂ := congrArg Real.log hV
  rw [log_prefactor hδ (zero_lt_one.trans hq) hB hA,
    Real.log_one] at h₁
  rw [log_prefactor hδ (zero_lt_one.trans hp) hA hB,
    Real.log_one] at h₂
  constructor
  · rw [hlogδ]
    apply (eq_div_iff hd.ne').mpr
    linear_combination h₁ + p*h₂
  · rw [hlogδ]
    apply (eq_div_iff hd.ne').mpr
    linear_combination q*h₁ + h₂

end RadialPower.LocalDefects
