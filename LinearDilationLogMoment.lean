import LinearDilationMass
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option warningAsError true

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace RadialPower.ProjectedLinear

theorem radial_dilation_log_integral {w dw : ℝ → ℝ}
    (hw : ContinuousOn w (Ici 0)) (hdw : ContinuousOn dw (Ici 0))
    (hder : ∀ r ≥ 0, HasDerivAt w (dw r) r)
    (hi : IntegrableOn (fun r => r * Real.exp (w r)) (Ioi 0))
    (hli : IntegrableOn (fun r => (r * Real.log r) * Real.exp (w r)) (Ioi 0))
    (hbound : ∃ C : ℝ, ∀ r ≥ 0, |2 + r * dw r| ≤ C)
    (hfar : Tendsto (fun r => r^2 * Real.log r * Real.exp (w r)) atTop (𝓝 0)) :
    IntegrableOn (fun r => (r * Real.log r) * Real.exp (w r) * (2 + r * dw r)) (Ioi 0) ∧
      (∫ r in Ioi 0, (r * Real.log r) * Real.exp (w r) * (2 + r * dw r)) =
        -(∫ r in Ioi 0, r * Real.exp (w r)) := by
  obtain ⟨C, hC⟩ := hbound
  have hc : ContinuousOn (fun r => 2 + r * dw r) (Ici 0) :=
    continuousOn_const.add (continuousOn_id.mul hdw)
  have he : ContinuousOn (fun r => Real.exp (w r)) (Ici 0) :=
    Real.continuous_exp.comp_continuousOn hw
  have hl : ContinuousOn (fun r : ℝ => r * Real.log r) (Ici 0) :=
    Real.continuous_mul_log.continuousOn
  have hbi :
      IntegrableOn
        (fun r => (r * Real.log r) * Real.exp (w r) * (2 + r * dw r))
        (Ioi 0) :=
    hli.mul_bdd
      ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        simpa only [Real.norm_eq_abs] using hC r hr.le)
  refine ⟨hbi, ?_⟩
  have hsum :
      IntegrableOn
        (fun r =>
          (r * Real.log r) * Real.exp (w r) * (2 + r * dw r) +
            r * Real.exp (w r))
        (Ioi 0) :=
    hbi.add hi
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hsum tendsto_id
  have hprim (R : ℝ) (hR : 0 ≤ R) :
      (∫ r in 0..R,
        (r * Real.log r) * Real.exp (w r) * (2 + r * dw r) +
          r * Real.exp (w r)) =
        (R * Real.log R) * (R * Real.exp (w R)) := by
    have hp :
        ContinuousOn
          (fun r => (r * Real.log r) * (r * Real.exp (w r)))
          (Icc 0 R) :=
      (hl.mul (continuousOn_id.mul he)).mono (fun r hr => hr.1)
    have hpd (r : ℝ) (hr : r ∈ Ioo 0 R) :
        HasDerivAt
          (fun t => (t * Real.log t) * (t * Real.exp (w t)))
          ((r * Real.log r) * Real.exp (w r) * (2 + r * dw r) +
            r * Real.exp (w r))
          r := by
      convert!
        (Real.hasDerivAt_mul_log hr.1.ne').mul
          ((hasDerivAt_id r).mul (hder r hr.1.le).exp)
        using 1
      simp only [Pi.mul_apply, id_eq]
      ring
    have hci :
        ContinuousOn
          (fun r =>
            (r * Real.log r) * Real.exp (w r) * (2 + r * dw r) +
              r * Real.exp (w r))
          (Icc 0 R) :=
      (((hl.mul he).mul hc).add (continuousOn_id.mul he)).mono
        (fun r hr => hr.1)
    have hh :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        hR hp hpd (hci.intervalIntegrable_of_Icc hR)
    simpa only [zero_mul, sub_zero] using hh
  have hg :
      Tendsto
        (fun R : ℝ => (R * Real.log R) * (R * Real.exp (w R)))
        atTop (𝓝 0) :=
    hfar.congr' (Filter.Eventually.of_forall (fun R => by ring))
  have hzero :
      Tendsto
        (fun R : ℝ =>
          ∫ r in 0..R,
            (r * Real.log r) * Real.exp (w r) * (2 + r * dw r) +
              r * Real.exp (w r))
        atTop (𝓝 0) :=
    hg.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      exact (hprim R hR).symm)
  have hz :
      (∫ r in Ioi 0,
        (r * Real.log r) * Real.exp (w r) * (2 + r * dw r) +
          r * Real.exp (w r)) = 0 :=
    tendsto_nhds_unique hlim hzero
  rw [integral_add hbi hi] at hz
  linarith

end RadialPower.ProjectedLinear
