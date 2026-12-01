import TransportSourceIncrement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set
open scoped Topology
namespace RadialPower.Residual
open ProjectionCell

/-- The physical source prefactor is the actual amplitude power. -/
theorem source_scale_hasDerivAt {L : ℝ → ℝ} {t dL : ℝ}
    (hL : HasDerivAt L dL t) (p q : ℝ) :
    HasDerivAt (fun s => (amplitudeV p q (L s))^p)
      ((amplitudeV p q (L t))^p * (2*p*(q+1)/(p*q-1)*dL)) t := by
  have hA := (((hL.const_mul (2*(q+1))).sub_const (q*Real.log q)).sub_const
    (Real.log p)).div_const (p*q-1)
  have heq : (fun s => (amplitudeV p q (L s))^p) =
      (fun s => Real.exp (((2*(q+1)*L s-q*Real.log q-Real.log p)/(p*q-1))*p)) := by
    funext s
    exact (Real.exp_mul _ _).symm
  rw [heq]
  convert! (hA.mul_const p).exp using 1
  rw [Real.exp_mul]
  change (amplitudeV p q (L t))^p * _ = (amplitudeV p q (L t))^p * _
  congr 1
  ring

/-- Uniform boundedness of the logarithmic derivative coefficient loses
no factor p when both original exponents are at least two. -/
theorem source_scale_log_coefficient_bound {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    0 ≤ 2*p*(q+1)/(p*q-1) ∧ 2*p*(q+1)/(p*q-1) ≤ 4 := by
  have hprod : 2*p ≤ p*q := by
    simpa only [mul_comm p 2] using
      (mul_le_mul_of_nonneg_left hq (show 0 ≤ p by linarith))
  have hden : 0 < p*q-1 := by linarith
  constructor
  · positivity
  · apply (div_le_iff₀ hden).mpr
    nlinarith

/-- Exact moving physical source difference, with the amplitude and scale
derivative retained. All scalar derivatives are constructed internally from
the actual amplitude and positive-part source. -/
theorem physical_source_increment_hasDerivAt {L v e : ℝ → ℝ} {t dL dv de : ℝ}
    {p q : ℝ} (hp : 1 < p)
    (hL : HasDerivAt L dL t) (hv : HasDerivAt v dv t) (he : HasDerivAt e de t) :
    HasDerivAt
      (fun s => (max ((amplitudeV p q (L s)/p)*(p+v s+e s)) 0)^p -
        (max ((amplitudeV p q (L s)/p)*(p+v s)) 0)^p)
      ((amplitudeV p q (L t))^p *
        ((2*p*(q+1)/(p*q-1)*dL)*(powerSource p (v t+e t)-powerSource p (v t)) +
          (deriv (powerSource p) (v t+e t)-deriv (powerSource p) (v t))*dv +
          deriv (powerSource p) (v t+e t)*de)) t := by
  have hF : Differentiable ℝ (powerSource p) := fun x => (powerSource_hasDerivAt hp x).differentiableAt
  have hinc := source_increment_hasDerivAt hF hv he
  have hprod := (source_scale_hasDerivAt hL p q).mul hinc
  have heq :
      (fun s => (max ((amplitudeV p q (L s)/p)*(p+v s+e s)) 0)^p -
        (max ((amplitudeV p q (L s)/p)*(p+v s)) 0)^p) =
      (fun s => (amplitudeV p q (L s))^p * (powerSource p (v s+e s)-powerSource p (v s))) := by
    funext s
    have hB : 0 < amplitudeV p q (L s) := Real.exp_pos _
    rw [add_assoc, scaled_cell_power (by linarith : 0 < p) hB,
      scaled_cell_power (by linarith : 0 < p) hB]
    ring
  rw [heq]
  convert! hprod using 1
  ring

end RadialPower.Residual
