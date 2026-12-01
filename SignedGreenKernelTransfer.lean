import Mathlib

set_option autoImplicit false

/-! Module SignedGreenKernelTransfer. -/

namespace RadialPower.SignedGreen

open MeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem integrable_compact_mul
    {A B : Plane → ℝ}
    (hA : Continuous A) (hcA : HasCompactSupport A)
    (hB : Continuous B) :
    Integrable (fun y : Plane => A y * B y) volume :=
  (hA.mul hB).integrable_of_hasCompactSupport hcA.mul_right

private theorem continuous_directional_fderiv
    {K : Plane → ℝ} (hK : ContDiff ℝ 1 K) (v : Plane) :
    Continuous (fun y : Plane => fderiv ℝ K y v) :=
  (hK.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem integrable_directional_fderiv
    {K : Plane → ℝ}
    (hK : ContDiff ℝ 1 K) (hcK : HasCompactSupport K)
    (v : Plane) :
    Integrable (fun y : Plane => fderiv ℝ K y v) volume :=
  (continuous_directional_fderiv hK v).integrable_of_hasCompactSupport
    (hcK.fderiv_apply ℝ v)

theorem integral_directional_fderiv_eq_zero
    {K : Plane → ℝ}
    (hK : ContDiff ℝ 1 K) (hcK : HasCompactSupport K)
    (v : Plane) :
    (∫ y : Plane, fderiv ℝ K y v) = 0 := by
  have hderiv :
      Integrable
        (fun y : Plane => fderiv ℝ K y v * (1 : ℝ)) volume := by
    simpa using integrable_directional_fderiv hK hcK v
  have hzero :
      Integrable
        (fun y : Plane => K y * fderiv ℝ (fun _ : Plane => (1 : ℝ)) y v)
        volume := by
    simp
  have hprod :
      Integrable (fun y : Plane => K y * (1 : ℝ)) volume := by
    simpa using hK.continuous.integrable_of_hasCompactSupport hcK
  have hibp :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := K) (g := fun _ : Plane => (1 : ℝ))
      (v := v) hderiv hzero hprod
      (fun y _ => (hK.differentiable one_ne_zero).differentiableAt)
      (fun y _ => differentiableAt_const (1 : ℝ))
  have hz : (0 : ℝ) = -(∫ y : Plane, fderiv ℝ K y v) := by
    simpa using hibp
  linarith

theorem integral_directional_fderiv_mul_transfer
    {K N : Plane → ℝ}
    (hK : ContDiff ℝ 1 K) (hcK : HasCompactSupport K)
    (hN : ContDiff ℝ 1 N)
    (x v : Plane) :
    (∫ y : Plane, fderiv ℝ K y v * N (x - y)) =
      ∫ y : Plane, K y * fderiv ℝ N (x - y) v := by
  have hg : ContDiff ℝ 1 (fun y : Plane => N (x - y)) :=
    hN.comp (contDiff_const.sub contDiff_id)
  have hd (y : Plane) :
      fderiv ℝ (fun z : Plane => N (x - z)) y v =
        -(fderiv ℝ N (x - y) v) := by
    have hchain :=
      ((hN.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp y
        ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    simpa [Function.comp_def, Pi.sub_apply, id_eq] using
      congrArg (fun L : Plane →L[ℝ] ℝ => L v) hchain.fderiv
  have hleft :
      Integrable
        (fun y : Plane => fderiv ℝ K y v * N (x - y)) volume :=
    integrable_compact_mul
      (continuous_directional_fderiv hK v)
      (hcK.fderiv_apply ℝ v) hg.continuous
  have hright :
      Integrable
        (fun y : Plane =>
          K y * fderiv ℝ (fun z : Plane => N (x - z)) y v) volume :=
    integrable_compact_mul hK.continuous hcK
      (continuous_directional_fderiv hg v)
  have hprod :
      Integrable (fun y : Plane => K y * N (x - y)) volume :=
    integrable_compact_mul hK.continuous hcK hg.continuous
  have hibp :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := K) (g := fun y : Plane => N (x - y))
      (v := v) hleft hright hprod
      (fun y _ => (hK.differentiable one_ne_zero).differentiableAt)
      (fun y _ => (hg.differentiable one_ne_zero).differentiableAt)
  have heq :
      -(∫ y : Plane, K y * fderiv ℝ N (x - y) v) =
        -(∫ y : Plane, fderiv ℝ K y v * N (x - y)) := by
    simpa only [hd, mul_neg, integral_neg] using hibp
  linarith

theorem integral_directional_fderiv_mul_cancel
    {K Q : Plane → ℝ}
    (hK : ContDiff ℝ 1 K) (hcK : HasCompactSupport K)
    (hQ : Continuous Q)
    (x v : Plane) :
    (∫ y : Plane, fderiv ℝ K y v * Q (x - y)) =
      ∫ y : Plane, fderiv ℝ K y v * (Q (x - y) - Q x) := by
  have hleft :
      Integrable
        (fun y : Plane => fderiv ℝ K y v * Q (x - y)) volume :=
    integrable_compact_mul
      (continuous_directional_fderiv hK v)
      (hcK.fderiv_apply ℝ v)
      (hQ.comp (continuous_const.sub continuous_id))
  have hconst :
      Integrable
        (fun y : Plane => fderiv ℝ K y v * Q x) volume :=
    integrable_compact_mul
      (continuous_directional_fderiv hK v)
      (hcK.fderiv_apply ℝ v) continuous_const
  simp_rw [mul_sub]
  rw [integral_sub hleft hconst, integral_mul_const,
    integral_directional_fderiv_eq_zero hK hcK v]
  simp

end RadialPower.SignedGreen
