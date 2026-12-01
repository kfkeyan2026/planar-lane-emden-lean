import ResidualSourcePerturbation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set

namespace RadialPower.Residual

def scalarNonlinearRemainder (f : ℝ → ℝ) (b e : ℝ) : ℝ :=
  f (b + e) - f b - deriv f b * e

theorem scalarNonlinearRemainder_hasDerivAt
    {f : ℝ → ℝ} {b x : ℝ} (hf : Differentiable ℝ f) :
    HasDerivAt (scalarNonlinearRemainder f b)
      (deriv f (b + x) - deriv f b) x := by
  show HasDerivAt (fun y : ℝ => f (b + y) - f b - deriv f b * y)
    (deriv f (b + x) - deriv f b) x
  have h := (((hf (b + x)).hasDerivAt.comp x
    ((hasDerivAt_id x).const_add b)).sub_const (f b)).sub
    ((hasDerivAt_id x).const_mul (deriv f b))
  convert! h using 1
  ring

theorem scalar_nonlinear_remainder_lipschitz
    {f : ℝ → ℝ} {b R D e d : ℝ}
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hf : Differentiable ℝ f)
    (hdf : Differentiable ℝ (deriv f))
    (hsecond : ∀ x : ℝ, |x| ≤ R →
      |deriv (deriv f) (b + x)| ≤ D)
    (he : |e| ≤ R) (hd : |d| ≤ R) :
    |scalarNonlinearRemainder f b e -
      scalarNonlinearRemainder f b d| ≤ D * R * |e - d| := by
  have hbound (x : ℝ) (hx : x ∈ Icc (-R) R) :
      ‖deriv (scalarNonlinearRemainder f b) x‖ ≤ D * R := by
    have hxabs : |x| ≤ R := abs_le.mpr hx
    rw [(scalarNonlinearRemainder_hasDerivAt hf).deriv,
      Real.norm_eq_abs]
    exact
      (bounded_shift_difference hR hdf hsecond hxabs).trans
        (mul_le_mul_of_nonneg_left hxabs hD)
  have hemem : e ∈ Icc (-R) R := abs_le.mp he
  have hdmem : d ∈ Icc (-R) R := abs_le.mp hd
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (scalarNonlinearRemainder_hasDerivAt
        (b := b) (x := x) hf).differentiableAt)
      hbound hdmem hemem

theorem scalar_nonlinear_remainder_quadratic
    {f : ℝ → ℝ} {b R D e : ℝ}
    (_hR : 0 ≤ R) (hD : 0 ≤ D) (hf : Differentiable ℝ f)
    (hdf : Differentiable ℝ (deriv f))
    (hsecond : ∀ x : ℝ, |x| ≤ R →
      |deriv (deriv f) (b + x)| ≤ D)
    (he : |e| ≤ R) :
    |scalarNonlinearRemainder f b e| ≤ D * |e| ^ 2 := by
  have hsmall (x : ℝ) (hx : |x| ≤ |e|) :
      |deriv (deriv f) (b + x)| ≤ D :=
    hsecond x (hx.trans he)
  have h := scalar_nonlinear_remainder_lipschitz
    (b := b) (R := |e|) (D := D) (e := e) (d := 0)
    (abs_nonneg e) hD hf hdf hsmall (le_refl _)
    (by rw [abs_zero]; exact abs_nonneg e)
  simpa [scalarNonlinearRemainder, pow_two, mul_assoc] using h

end RadialPower.Residual
