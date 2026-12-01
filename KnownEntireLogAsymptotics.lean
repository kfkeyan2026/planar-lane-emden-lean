import KnownEntireClippedLog
import KnownEntireNegativeLogTail
import NecessaryPotentialLogBound

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PlanarPDE.KnownEntire
open RadialPower.ReversePohozaev

private theorem clipped_log_continuous_right (x : ℂ) :
    Continuous (clippedLogRemainder x) := by
  unfold clippedLogRemainder
  exact ((continuous_const.max (continuous_const.sub continuous_id).norm).log
    (fun y => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left (1:ℝ) ‖x-y‖)))).sub
    continuous_const

theorem clipped_log_integral_integrable {f : ℂ → ℝ}
    (hf : Continuous f) (hi : Integrable f) (hn : ∀y,0≤f y)
    (hlog : Integrable (fun y => f y*Real.log (1+‖y‖))) (x : ℂ) :
    Integrable (fun y => f y*clippedLogRemainder x y) := by
  apply (hlog.add (hi.mul_const (Real.log 2))).mono'
    (hf.mul (clipped_log_continuous_right x)).aestronglyMeasurable
  filter_upwards [] with y
  change ‖f y*clippedLogRemainder x y‖ ≤ f y*Real.log (1+‖y‖)+f y*Real.log 2
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn y)]
  have hh := mul_le_mul_of_nonneg_left (clipped_log_remainder_bound x y) (hn y)
  simpa only [mul_add] using hh

theorem clipped_log_integral_tendsto_zero {f : ℂ → ℝ}
    (hf : Continuous f) (hi : Integrable f) (hn : ∀y,0≤f y)
    (hlog : Integrable (fun y => f y*Real.log (1+‖y‖))) :
    Tendsto (fun x : ℂ => ∫y,f y*clippedLogRemainder x y) (cocompact ℂ) (𝓝 0) := by
  let : (cocompact ℂ).IsCountablyGenerated := by
    rw [←Metric.cobounded_eq_cocompact,←comap_norm_atTop]
    infer_instance
  have hh := tendsto_integral_filter_of_dominated_convergence
    (l:=cocompact ℂ) (F:=fun x y=>f y*clippedLogRemainder x y) (f:=fun _=>(0:ℝ))
    (fun y=>f y*Real.log (1+‖y‖)+f y*Real.log 2)
    (Eventually.of_forall (fun x=>(hf.mul (clipped_log_continuous_right x)).aestronglyMeasurable))
    (Eventually.of_forall (fun x=>ae_of_all _ (fun y=>by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn y)]
      simpa only [mul_add] using
        mul_le_mul_of_nonneg_left (clipped_log_remainder_bound x y) (hn y))))
    (hlog.add (hi.mul_const (Real.log 2)))
    (ae_of_all _ (fun y=>by
      simpa only [mul_zero] using
        (clipped_log_remainder_tendsto tendsto_norm_cocompact_atTop y).const_mul (f y)))
  simpa only [integral_zero] using hh

theorem log_norm_eq_clipped_sub_negative (z : ℂ) :
    Real.log ‖z‖=Real.log (max 1 ‖z‖)-negativeLogKernel z := by
  by_cases hz : ‖z‖<1
  · have hm : z∈ball (0:ℂ) 1 := by simpa only [mem_ball,dist_zero_right] using hz
    have hl := Real.log_nonpos (norm_nonneg z) hz.le
    rw [max_eq_left hz.le,Real.log_one,negativeLogKernel,indicator_of_mem hm,
      max_eq_left (by linarith : 0≤-Real.log ‖z‖)]
    ring
  · have hm : z∉ball (0:ℂ) 1 := by simpa only [mem_ball,dist_zero_right] using hz
    rw [max_eq_right (le_of_not_gt hz),negativeLogKernel,indicator_of_notMem hm,sub_zero]

/-- The actual renormalized Newton potential has a direction-independent
constant logarithmic correction. No radiality or target asymptotic is assumed. -/
theorem renormalized_potential_log_correction_tendsto {f : ℂ → ℝ}
    (hf : Continuous f) (hi : Integrable f) (hn : ∀y,0≤f y)
    {M : ℝ} (hM : 0≤M) (hb : ∀y,f y≤M)
    (hlog : Integrable (fun y=>f y*Real.log (1+‖y‖)))
    (ht : Tendsto f (cocompact ℂ) (𝓝 0)) :
    Tendsto (fun x : ℂ => renormalizedLogPotential f x+
      ((∫y,f y)/(2*Real.pi))*Real.log (1+‖x‖)) (cocompact ℂ)
      (𝓝 ((∫y,f y*Real.log (1+‖y‖))/(2*Real.pi))) := by
  let J := ∫y,f y*Real.log (1+‖y‖)
  have he (x : ℂ) : renormalizedLogPotential f x+
      ((∫y,f y)/(2*Real.pi))*Real.log (1+‖x‖) =
      (J-(∫y,f y*clippedLogRemainder x y)+
        (∫y,f y*negativeLogKernel (x-y)))/(2*Real.pi) := by
    have hc := clipped_log_integral_integrable hf hi hn hlog x
    have hneg := integrable_mul_negativeLogKernel hf hM hn hb x
    have hlin := hi.mul_const (Real.log (1+‖x‖))
    have hsplit : (fun y=>f y*(Real.log ‖x-y‖-Real.log (1+‖y‖))) =
        (fun y=>(f y*clippedLogRemainder x y+f y*Real.log (1+‖x‖))-
          f y*negativeLogKernel (x-y)-f y*Real.log (1+‖y‖)) := by
      funext y
      rw [log_norm_eq_clipped_sub_negative]
      dsimp only [clippedLogRemainder]
      ring
    unfold renormalizedLogPotential
    have hs1 := integral_sub ((hc.add hlin).sub hneg) hlog
    have hs2 := integral_sub (hc.add hlin) hneg
    have hs3 := integral_add hc hlin
    simp only [Pi.sub_def,Pi.add_def] at hs1 hs2 hs3
    rw [hsplit,hs1,hs2,hs3,integral_mul_const]
    dsimp only [J]
    ring
  have hh := ((tendsto_const_nhds : Tendsto (fun _ : ℂ => J)
    (cocompact ℂ) (𝓝 J)).sub (clipped_log_integral_tendsto_zero hf hi hn hlog)).add
    (negative_log_convolution_tendsto_zero hf hn hM hb ht)
  have hout := hh.div_const (2*Real.pi)
  simp only [sub_zero,add_zero] at hout
  exact hout.congr (fun x=>(he x).symm)

end PlanarPDE.KnownEntire
