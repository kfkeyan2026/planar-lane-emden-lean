import TransportPhysicalCalculus

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

noncomputable section
open scoped Topology

namespace RadialPower.Matching
open ProjectionCell

theorem physical_cell_amplitude_chain {L u v : ℝ → ℝ} {L' u' v' : ℝ}
    (hL : HasDerivAt L L' 0) (hu : HasDerivAt u u' 0)
    (hv : HasDerivAt v v' 0) (p q : ℝ) :
    HasDerivAt (fun t => amplitudeU p q (L t)/q*(q+u t))
      (amplitudeU p q (L 0)/q *
        ((2*(p+1)/(p*q-1)) * L' * (q+u 0) + u')) 0 ∧
    HasDerivAt (fun t => amplitudeV p q (L t)/p*(p+v t))
      (amplitudeV p q (L 0)/p *
        ((2*(q+1)/(p*q-1)) * L' * (p+v 0) + v')) 0 := by
  constructor
  · have harg :=
      (((hL.const_mul (2 * (p + 1))).sub_const (p * Real.log p)).sub_const
        (Real.log q)).div_const (p * q - 1)
    have hprod :=
      (harg.exp.div_const q).mul
        ((hasDerivAt_const (0 : ℝ) q).add hu)
    change HasDerivAt (fun t => amplitudeU p q (L t)/q*(q+u t)) _ 0 at hprod
    exact hprod.congr_deriv (by dsimp [amplitudeU]; ring)
  · have harg :=
      (((hL.const_mul (2 * (q + 1))).sub_const (q * Real.log q)).sub_const
        (Real.log p)).div_const (p * q - 1)
    have hprod :=
      (harg.exp.div_const p).mul
        ((hasDerivAt_const (0 : ℝ) p).add hv)
    change HasDerivAt (fun t => amplitudeV p q (L t)/p*(p+v t)) _ 0 at hprod
    exact hprod.congr_deriv (by dsimp [amplitudeV]; ring)

end RadialPower.Matching
