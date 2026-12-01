import TransportSourceScaling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

namespace RadialPower.Residual

open ProjectionCell

theorem physical_single_source_hasDerivAt
    {L v : ℝ → ℝ} {t dL dv p q : ℝ}
    (hp : 1 < p) (hL : HasDerivAt L dL t) (hv : HasDerivAt v dv t) :
    HasDerivAt
      (fun s => (max ((amplitudeV p q (L s) / p) * (p + v s)) 0)^p)
      ((amplitudeV p q (L t))^p *
        ((2*p*(q+1)/(p*q-1)*dL) * powerSource p (v t) +
          deriv (powerSource p) (v t) * dv)) t := by
  have hsource :=
    ((powerSource_hasDerivAt hp (v t)).differentiableAt.hasDerivAt).comp t hv
  have hprod := (source_scale_hasDerivAt hL p q).mul hsource
  simp only [Function.comp_apply] at hprod
  have heq :
      (fun s => (max ((amplitudeV p q (L s) / p) * (p + v s)) 0)^p) =
      (fun s => (amplitudeV p q (L s))^p * powerSource p (v s)) := by
    funext s
    have hB : 0 < amplitudeV p q (L s) := Real.exp_pos _
    exact scaled_cell_power (by linarith : 0 < p) hB (v s)
  rw [heq]
  exact hprod.congr_deriv (by
    ring)

theorem transport_source_pair_bound
    {f g df dg c d v w S V W : ℝ}
    (_hS : 0 ≤ S) (hV : 0 ≤ V) (_hW : 0 ≤ W)
    (hf : |f| + |g| ≤ S * W) (hdf : |df| + |dg| ≤ S * W)
    (hc : |c| ≤ 4 * V) (hd : |d| ≤ 4 * V)
    (hv : |v| ≤ V) (hw : |w| ≤ V) :
    |c*f + df*v| + |d*g + dg*w| ≤ (5*V*S)*W := by
  have hcf : |c| * |f| ≤ (4 * V) * |f| :=
    mul_le_mul_of_nonneg_right hc (abs_nonneg f)
  have hdg : |d| * |g| ≤ (4 * V) * |g| :=
    mul_le_mul_of_nonneg_right hd (abs_nonneg g)
  have hdfv : |df| * |v| ≤ |df| * V :=
    mul_le_mul_of_nonneg_left hv (abs_nonneg df)
  have hdgw : |dg| * |w| ≤ |dg| * V :=
    mul_le_mul_of_nonneg_left hw (abs_nonneg dg)
  have hf' : (4 * V) * (|f| + |g|) ≤ (4 * V) * (S * W) :=
    mul_le_mul_of_nonneg_left hf (by positivity)
  have hdf' : V * (|df| + |dg|) ≤ V * (S * W) :=
    mul_le_mul_of_nonneg_left hdf hV
  calc
    |c*f + df*v| + |d*g + dg*w|
        ≤ (|c| * |f| + |df| * |v|) +
          (|d| * |g| + |dg| * |w|) := by
            simpa only [abs_mul] using
              add_le_add (abs_add_le (c*f) (df*v)) (abs_add_le (d*g) (dg*w))
    _ ≤ ((4 * V) * |f| + |df| * V) +
          ((4 * V) * |g| + |dg| * V) :=
      add_le_add (add_le_add hcf hdfv) (add_le_add hdg hdgw)
    _ = (4 * V) * (|f| + |g|) + V * (|df| + |dg|) := by ring
    _ ≤ (4 * V) * (S * W) + V * (S * W) := add_le_add hf' hdf'
    _ = (5*V*S)*W := by ring

end RadialPower.Residual
