import TransportNormalization
import TransportSourceScaling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

namespace RadialPower.Residual

open ProjectionCell

theorem amplitude_curve_hasDerivAt {L : ℝ → ℝ} {t dL : ℝ}
    (hL : HasDerivAt L dL t) (p q : ℝ) :
    HasDerivAt (fun s => amplitudeU p q (L s))
      ((2*(p+1)/(p*q-1)*dL)*amplitudeU p q (L t)) t ∧
    HasDerivAt (fun s => amplitudeV p q (L s))
      ((2*(q+1)/(p*q-1)*dL)*amplitudeV p q (L t)) t := by
  constructor
  · have hA := (((hL.const_mul (2*(p+1))).sub_const
        (p*Real.log p)).sub_const (Real.log q)).div_const (p*q-1)
    change HasDerivAt
      (fun s => Real.exp ((2*(p+1)*L s-p*Real.log p-Real.log q)/(p*q-1)))
      ((2*(p+1)/(p*q-1)*dL) *
        Real.exp ((2*(p+1)*L t-p*Real.log p-Real.log q)/(p*q-1))) t
    exact hA.exp.congr_deriv (by ring)
  · have hA := (((hL.const_mul (2*(q+1))).sub_const
        (q*Real.log q)).sub_const (Real.log p)).div_const (p*q-1)
    change HasDerivAt
      (fun s => Real.exp ((2*(q+1)*L s-q*Real.log q-Real.log p)/(p*q-1)))
      ((2*(q+1)/(p*q-1)*dL) *
        Real.exp ((2*(q+1)*L t-q*Real.log q-Real.log p)/(p*q-1))) t
    exact hA.exp.congr_deriv (by ring)

theorem amplitude_log_coefficient_bound {p q : ℝ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) :
    0 ≤ 2*(p+1)/(p*q-1) ∧ 2*(p+1)/(p*q-1) ≤ 2 := by
  have hprod : 2*p ≤ p*q := by
    simpa only [mul_comm p 2] using
      mul_le_mul_of_nonneg_left hq (show 0 ≤ p by linarith)
  have hden : 0 < p*q-1 := by linarith
  have hnum : p+1 ≤ p*q-1 := by
    nlinarith [mul_nonneg (show 0 ≤ p-2 by linarith)
      (show 0 ≤ q-2 by linarith)]
  constructor
  · exact div_nonneg (by linarith) hden.le
  · apply (div_le_iff₀ hden).mpr
    linarith

theorem amplitude_curve_log_bound {p q dL V : ℝ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (_hV : 0 ≤ V) (hdL : |dL| ≤ V) :
    |2*(p+1)/(p*q-1)*dL| ≤ 2*V ∧
    |2*(q+1)/(p*q-1)*dL| ≤ 2*V := by
  obtain ⟨hU0, hU2⟩ := amplitude_log_coefficient_bound hp hq
  have hVB :
      0 ≤ 2*(q+1)/(p*q-1) ∧ 2*(q+1)/(p*q-1) ≤ 2 := by
    simpa only [mul_comm q p] using amplitude_log_coefficient_bound hq hp
  obtain ⟨hV0, hV2⟩ := hVB
  constructor
  · rw [abs_mul, abs_of_nonneg hU0]
    exact mul_le_mul hU2 hdL (abs_nonneg dL) (by norm_num)
  · rw [abs_mul, abs_of_nonneg hV0]
    exact mul_le_mul hV2 hdL (abs_nonneg dL) (by norm_num)

theorem physical_normalized_perturbation_hasDerivAt
    {L E R : ℝ → ℝ} {t dL dE dR p q : ℝ}
    (hL : HasDerivAt L dL t) (hE : HasDerivAt E dE t)
    (hR : HasDerivAt R dR t) :
    HasDerivAt (fun s => normalizedPerturbation q (amplitudeU p q (L s)) (E s) (R s))
      (dE + (q/amplitudeU p q (L t))*(dR-(2*(p+1)/(p*q-1)*dL)*R t)) t ∧
    HasDerivAt (fun s => normalizedPerturbation p (amplitudeV p q (L s)) (E s) (R s))
      (dE + (p/amplitudeV p q (L t))*(dR-(2*(q+1)/(p*q-1)*dL)*R t)) t := by
  obtain ⟨hU, hV⟩ := amplitude_curve_hasDerivAt hL p q
  have hU0 : amplitudeU p q (L t) ≠ 0 := by
    exact (Real.exp_pos _).ne'
  have hV0 : amplitudeV p q (L t) ≠ 0 := by
    exact (Real.exp_pos _).ne'
  exact ⟨normalized_perturbation_hasDerivAt hU hU0 hE hR,
    normalized_perturbation_hasDerivAt hV hV0 hE hR⟩

end RadialPower.Residual
