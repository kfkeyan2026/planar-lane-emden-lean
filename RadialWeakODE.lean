import RadialWeakVolterraEstimates
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Topology

namespace PlanarRadial

lemma mul_log_absolutelyContinuous {r : ℝ} :
    AbsolutelyContinuousOnInterval (fun t : ℝ => t*Real.log t) 0 r := by
  have hi : IntervalIntegrable (fun t : ℝ => Real.log t+1) volume 0 r :=
    intervalIntegral.intervalIntegrable_log'.add intervalIntegrable_const
  have he : (fun x : ℝ => ∫ t in 0..x,Real.log t+1) = (fun x => x*Real.log x) := by
    funext x
    rw [intervalIntegral.integral_add intervalIntegral.intervalIntegrable_log' intervalIntegrable_const]
    simp only [integral_log,zero_mul,sub_zero,add_zero,intervalIntegral.integral_const,
      smul_eq_mul,mul_one]
    ring
  rw [←he]
  exact hi.absolutelyContinuousOnInterval_intervalIntegral (by simp)

/-- Absolutely continuous slopes and an a.e. radial ODE give the actual flux.
The source need not be continuous. -/
theorem weak_radial_flux {dz f : ℝ → ℝ}
    (hdz : ∀ r ≥ 0, AbsolutelyContinuousOnInterval dz 0 r)
    (hde : ∀ᵐ t : ℝ, 0<t → HasDerivAt dz (f t-dz t/t) t)
    {r : ℝ} (hr : 0 ≤ r) : r*dz r=∫ t in 0..r,t*f t := by
  have hac : AbsolutelyContinuousOnInterval (fun t => t*dz t) 0 r :=
    contDiffOn_id.absolutelyContinuousOnInterval.fun_mul (hdz r hr)
  have he : (∫ t in 0..r,deriv (fun t => t*dz t) t) = ∫ t in 0..r,t*f t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hde] with t htde ht
    rw [uIoc_of_le hr] at ht
    have hh := (hasDerivAt_id t).mul (htde ht.1)
    have hd : HasDerivAt (fun t => t*dz t) (t*f t) t := by
      convert! hh using 1
      simp only [id_eq]
      field_simp [ht.1.ne']
      ring
    exact hd.deriv
  have hh := hac.integral_deriv_eq_sub
  rw [he] at hh
  simpa only [zero_mul,sub_zero] using hh.symm

/-- A C1/locally absolutely continuous regular solution has the Volterra
identity even for merely locally integrable, discontinuous forcing. -/
theorem weak_radial_volterra {z dz f : ℝ → ℝ}
    (hz : ∀ r ≥ 0, AbsolutelyContinuousOnInterval z 0 r)
    (hdz : ∀ r ≥ 0, AbsolutelyContinuousOnInterval dz 0 r)
    (hf : LocallyIntegrableOn f (Ici 0))
    (hd : ∀ t ≥ 0, HasDerivAt z (dz t) t)
    (hde : ∀ᵐ t : ℝ, 0<t → HasDerivAt dz (f t-dz t/t) t)
    {r : ℝ} (hr : 0 < r) :
    z r=z 0+∫ t in 0..r,(t*Real.log (r/t))*f t := by
  let H : ℝ → ℝ := fun t => z t-(t*Real.log t)*dz t
  have hH : AbsolutelyContinuousOnInterval H 0 r :=
    (hz r hr.le).sub (mul_log_absolutelyContinuous.fun_mul (hdz r hr.le))
  have hHe : (∫ t in 0..r,deriv H t) = ∫ t in 0..r,-((t*Real.log t)*f t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hde] with t htde ht
    rw [uIoc_of_le hr.le] at ht
    have hh := (hd t ht.1.le).sub ((Real.hasDerivAt_mul_log ht.1.ne').mul (htde ht.1))
    have hdH : HasDerivAt H (-((t*Real.log t)*f t)) t := by
      convert! hh using 1
      field_simp [ht.1.ne']
      ring
    exact hdH.deriv
  have hh := hH.integral_deriv_eq_sub
  rw [hHe,intervalIntegral.integral_neg] at hh
  simp only [H,zero_mul,sub_zero] at hh
  have hfI : IntervalIntegrable f volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
    exact (hf.integrableOn_compact_subset (fun t (ht : t ∈ Icc 0 r) => ht.1)
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hfi : IntervalIntegrable (fun t => t*f t) volume 0 r :=
    hfI.continuousOn_mul continuousOn_id
  have hji : IntervalIntegrable (fun t => (t*Real.log t)*f t) volume 0 r :=
    hfI.continuousOn_mul Real.continuous_mul_log.continuousOn
  have hki : IntervalIntegrable (fun t => Real.log r*(t*f t)) volume 0 r := hfi.const_mul _
  have he : (∫ t in 0..r,(t*Real.log (r/t))*f t) =
      Real.log r*(∫ t in 0..r,t*f t)-∫ t in 0..r,(t*Real.log t)*f t := by
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub hki hji]
    apply intervalIntegral.integral_congr_Ioo_of_le hr.le
    intro t ht
    dsimp only
    rw [Real.log_div hr.ne' ht.1.ne']
    ring
  rw [he,←weak_radial_flux hdz hde hr.le]
  nlinarith only [hh]

end PlanarRadial

#print axioms PlanarRadial.mul_log_absolutelyContinuous
#print axioms PlanarRadial.weak_radial_flux
#print axioms PlanarRadial.weak_radial_volterra
