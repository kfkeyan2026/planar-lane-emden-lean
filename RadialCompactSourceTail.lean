import RadialPositiveFlux
import RadialEntirePohozaev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace RadialShooting

theorem integrable_halfline_of_zero_tail {g : ℝ → ℝ} (hc : ContinuousOn g (Ici 0))
    {R : ℝ} (hR : 0 ≤ R) (hz : ∀ r ≥ R, g r=0) : IntegrableOn g (Ioi 0) := by
  have hi : IntervalIntegrable g volume 0 R :=
    (hc.mono (fun r (hr : r ∈ Icc 0 R) => hr.1)).intervalIntegrable_of_Icc hR
  have hit : IntegrableOn g (Ioi R) := by
    apply (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0:ℝ)) (Ioi R) volume).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (hz r hr.le).symm
  rw [← Ioc_union_Ioi_eq_Ioi hR]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp hi).union hit

theorem integral_halfline_eq_interval_of_zero_tail {g : ℝ → ℝ}
    (hi : IntegrableOn g (Ioi 0)) {R : ℝ} (hR : 0 ≤ R) (hz : ∀ r ≥ R, g r=0) :
    (∫ r in Ioi 0,g r)=∫ r in 0..R,g r := by
  have hit := hi.mono_set (Ioi_subset_Ioi hR)
  have hh := intervalIntegral.integral_interval_add_Ioi hi hit
  have ht : (∫ r in Ioi R,g r)=0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    exact hz r hr.le
  rw [ht,add_zero] at hh
  exact hh.symm

/-- Once the actual source vanishes, the logarithmic expression is exact;
its slope and constant are the genuine half-line source moments. -/
theorem RegularEquation.exact_tail_of_compact_source {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw (fun r => -f r)) (hc : ContinuousOn f (Ici 0))
    {R : ℝ} (hR : 0 < R) (hz : ∀ r ≥ R,f r=0) :
    IntegrableOn (fun r => r*f r) (Ioi 0) ∧
    IntegrableOn (fun r => r*Real.log r*f r) (Ioi 0) ∧
    ∀ r ≥ R,
      w r = -(∫ t in Ioi 0,t*f t)*Real.log r+
        (w 0+∫ t in Ioi 0,t*Real.log t*f t) ∧
      r*dw r = -(∫ t in Ioi 0,t*f t) := by
  have hi := integrable_halfline_of_zero_tail (g := fun r => r*f r) (continuousOn_id.mul hc) hR.le
    (fun r hr => by rw [hz r hr,mul_zero])
  have hj := integrable_halfline_of_zero_tail (g := fun r => r*Real.log r*f r) (Real.continuous_mul_log.continuousOn.mul hc) hR.le
    (fun r hr => by rw [hz r hr,mul_zero])
  refine ⟨hi,hj,?_⟩
  intro r hr
  have hr0 : 0<r := hR.trans_le hr
  have hm := integral_halfline_eq_interval_of_zero_tail hi hr0.le
    (fun t ht => by rw [hz t (hr.trans ht),mul_zero])
  have hn := integral_halfline_eq_interval_of_zero_tail hj hr0.le
    (fun t ht => by rw [hz t (hr.trans ht),mul_zero])
  have hv := h.volterra hr0
  rw [← potential_volterra (f := fun t => -f t) hc.neg hr0,radialPotential] at hv
  simp only [mul_neg,intervalIntegral.integral_neg] at hv
  have hf := h.flux hr0.le
  change r*dw r=∫ t in 0..r,t*(-f t) at hf
  simp only [mul_neg,intervalIntegral.integral_neg] at hf
  rw [←hm,←hn] at hv
  rw [←hm] at hf
  constructor
  · linarith
  · exact hf

end RadialShooting

#print axioms RadialShooting.integrable_halfline_of_zero_tail
#print axioms RadialShooting.integral_halfline_eq_interval_of_zero_tail
#print axioms RadialShooting.RegularEquation.exact_tail_of_compact_source
