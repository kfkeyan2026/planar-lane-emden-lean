import ReversePohozaevPotentialUpper
import ReversePohozaevRenormalizedKernelBound

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PlanarArxiv.Multicore
open RadialPower.ReversePohozaev

theorem min_log_norm_negative_kernel (z : ℂ) :
    min (Real.log ‖z‖) 0 = -negativeLogKernel z := by
  by_cases hz : ‖z‖<1
  · have hm : z∈ball (0:ℂ) 1 := by simpa only [mem_ball,dist_zero_right] using hz
    have hl := Real.log_nonpos (norm_nonneg z) hz.le
    rw [negativeLogKernel,indicator_of_mem hm,min_eq_left hl,max_eq_left (by linarith)]
    ring
  · have hm : z∉ball (0:ℂ) 1 := by simpa only [mem_ball,dist_zero_right] using hz
    have hl := Real.log_nonneg (le_of_not_gt hz)
    rw [negativeLogKernel,indicator_of_notMem hm,min_eq_right hl,neg_zero]

theorem bounded_negative_log_integrable {f : ℂ→ℝ} (hf : AEStronglyMeasurable f volume)
    {M : ℝ} (_hM : 0≤M) (hn : ∀z,0≤f z) (hb : ∀z,f z≤M) (x : ℂ) :
    Integrable (fun z=>f z*negativeLogKernel (x-z)) := by
  have hm : AEStronglyMeasurable (fun z=>f z*negativeLogKernel (x-z)) volume :=
    hf.mul (measurable_negativeLogKernel.comp
      (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
  apply ((integrable_negativeLogKernel_sub_left x).const_mul M).mono' hm
  exact Eventually.of_forall fun z=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn z) (negativeLogKernel_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hb z) (negativeLogKernel_nonneg _)

theorem bounded_negative_log_integral_le {f : ℂ→ℝ} (hf : AEStronglyMeasurable f volume)
    {M : ℝ} (hM : 0≤M) (hn : ∀z,0≤f z) (hb : ∀z,f z≤M) (x : ℂ) :
    (∫z,f z*negativeLogKernel (x-z))≤M*(∫z:ℂ,negativeLogKernel z) := by
  have hh := integral_mono (bounded_negative_log_integrable hf hM hn hb x)
    ((integrable_negativeLogKernel_sub_left x).const_mul M)
    (fun z=>mul_le_mul_of_nonneg_right (hb z) (negativeLogKernel_nonneg _))
  simpa only [integral_const_mul,integral_negativeLogKernel_sub_left] using hh

/-- Global boundedness replaces continuity for the genuine renormalized
logarithmic kernel. Its only singularity is controlled by the integrable
negative logarithmic kernel, uniformly under translation. -/
theorem bounded_renormalized_kernel_integrable {f : ℂ→ℝ}
    (hf : AEStronglyMeasurable f volume) (hi : Integrable f)
    {M : ℝ} (hM : 0≤M) (hn : ∀z,0≤f z) (hb : ∀z,f z≤M) (x : ℂ) :
    Integrable (fun z=>f z*(Real.log ‖x-z‖-Real.log (1+‖z‖))) := by
  let L := Real.log (1+‖x‖)
  have hL : 0≤L := Real.log_nonneg (by simp)
  have h2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hneg := bounded_negative_log_integrable hf hM hn hb x
  have hm : AEStronglyMeasurable (fun z=>f z*(Real.log ‖x-z‖-Real.log (1+‖z‖))) volume :=
    hf.mul (show Measurable (fun z:ℂ=>Real.log ‖x-z‖-Real.log (1+‖z‖)) by fun_prop).aestronglyMeasurable
  apply ((hi.mul_const (L+Real.log 2)).add hneg).mono' hm
  exact Eventually.of_forall fun z=>by
    have hu := renormalized_log_kernel_upper x z
    have hl := renormalized_log_kernel_lower x z
    rw [min_log_norm_negative_kernel] at hl
    have ha : |Real.log ‖x-z‖-Real.log (1+‖z‖)|≤L+Real.log 2+negativeLogKernel (x-z) :=
      abs_le.mpr ⟨by dsimp [L]; linarith,by dsimp [L]; linarith [negativeLogKernel_nonneg (x-z)]⟩
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn z)]
    have hh := mul_le_mul_of_nonneg_left ha (hn z)
    simpa only [Pi.add_apply,mul_add] using hh

end PlanarArxiv.Multicore
