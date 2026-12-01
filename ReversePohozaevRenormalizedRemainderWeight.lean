import ReversePohozaevRenormalizedPotential
import ReversePohozaevRenormalizedKernelBound

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set MeasureTheory
namespace RadialPower.ReversePohozaev

theorem measurable_renormalizedLogPotential {f : ℂ→ℝ} (hf : Measurable f) :
    Measurable (renormalizedLogPotential f) := by
  have hm : Measurable (fun p : ℂ × ℂ =>
      f p.2*(Real.log ‖p.1-p.2‖-Real.log (1+‖p.2‖))) := by
    exact (hf.comp measurable_snd).mul
      (((continuous_fst.sub continuous_snd).norm.measurable.log).sub
        ((continuous_const.add continuous_snd.norm).measurable.log))
  exact measurable_const.mul hm.stronglyMeasurable.integral_prod_right'.measurable

/-- The literal renormalized remainder has integrable weighted exponential.
This supplies growth control once harmonicity is separately established. -/
theorem renormalized_remainder_weight_integrable {f u : ℂ→ℝ}
    (hfc : Continuous f) (hfi : Integrable f) (hfn : ∀y,0≤f y)
    (hu : Measurable u) (hei : Integrable (fun x=>Real.exp (u x))) :
    let m := (∫y,f y)/(2*Real.pi)
    Integrable (fun x=>Real.exp (u x-renormalizedLogPotential f x)/(1+‖x‖)^m) := by
  dsimp only
  let m := (∫y,f y)/(2*Real.pi)
  have hN := measurable_renormalizedLogPotential hfc.measurable
  have hm : Measurable (fun x=>Real.exp (u x-renormalizedLogPotential f x)/(1+‖x‖)^m) :=
    (hu.sub hN).exp.div ((continuous_const.add continuous_norm).measurable.pow_const m)
  apply hei.mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  have hb : 0<1+‖x‖ := by positivity
  have hden : 0<(1+‖x‖)^m := Real.rpow_pos_of_pos hb _
  have hlow := renormalized_log_integral_lower hfi hfn x
    (integrable_renormalized_log_kernel hfc hfi x)
  change -m*Real.log (1+‖x‖)≤renormalizedLogPotential f x at hlow
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hden.le)]
  apply (div_le_iff₀ hden).mpr
  rw [Real.rpow_def_of_pos hb,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

end RadialPower.ReversePohozaev
