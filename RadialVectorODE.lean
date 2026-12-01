import RadialVolterraFluxBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Topology

namespace PlanarRadial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem radial_vector_flux {dz f : ℝ → E}
    (hdc : ContinuousOn dz (Ici 0)) (hf : ContinuousOn f (Ici 0))
    (hde : ∀ t > 0, HasDerivAt dz (f t-t⁻¹ • dz t) t)
    {r : ℝ} (hr : 0 ≤ r) : r • dz r = ∫ t in 0..r,t • f t := by
  have hc : ContinuousOn (fun t => t • dz t) (Icc 0 r) :=
    continuousOn_id.smul (hdc.mono (fun t ht => ht.1))
  have hd : ∀ t ∈ Ioo 0 r, HasDerivAt (fun t => t • dz t) (t • f t) t := by
    intro t ht
    convert! (hasDerivAt_id t).smul (hde t ht.1) using 1
    simp only [id_eq,one_smul,smul_sub,smul_smul,mul_inv_cancel₀ ht.1.ne',one_smul]
    module
  have hi : IntervalIntegrable (fun t => t • f t) volume 0 r :=
    ((continuousOn_id.smul hf).mono (fun t ht => ht.1)).intervalIntegrable_of_Icc hr
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hc hd hi
  simpa only [zero_smul,sub_zero] using h.symm

theorem radial_vector_volterra {z dz f : ℝ → E}
    (hc : ContinuousOn z (Ici 0)) (hdc : ContinuousOn dz (Ici 0))
    (hf : ContinuousOn f (Ici 0))
    (hd : ∀ t ≥ 0, HasDerivAt z (dz t) t)
    (hde : ∀ t > 0, HasDerivAt dz (f t-t⁻¹ • dz t) t)
    {r : ℝ} (hr : 0 < r) :
    z r=z 0+∫ t in 0..r,(t*Real.log (r/t)) • f t := by
  let F : ℝ → E := fun t => ∫ s in 0..t,s • f s
  have hflux (t : ℝ) (ht : 0 ≤ t) : t • dz t=F t := radial_vector_flux hdc hf hde ht
  have hFd (t : ℝ) (ht : 0 < t) : HasDerivAt F (t • f t) t := by
    have hcs : ContinuousOn (fun t => t • f t) (Ici 0) := continuousOn_id.smul hf
    have hi : IntervalIntegrable (fun t => t • f t) volume 0 t :=
      (hcs.mono (fun t ht => ht.1)).intervalIntegrable_of_Icc ht.le
    exact intervalIntegral.integral_hasDerivAt_right hi
      ⟨Ici 0,Ici_mem_nhds ht,hcs.aestronglyMeasurable measurableSet_Ici⟩
      (hcs.continuousAt (Ici_mem_nhds ht))
  let H : ℝ → E := fun t => z t-Real.log t • F t
  have hml : ContinuousOn (fun t => Real.log t • F t) (Icc 0 r) := by
    have hh := Real.continuous_mul_log.continuousOn.smul (hdc.mono (fun t (ht : t ∈ Icc 0 r) => ht.1))
    apply hh.congr
    intro t ht
    change Real.log t • F t=(t*Real.log t) • dz t
    rw [←hflux t ht.1,smul_smul,mul_comm]
  have hHc : ContinuousOn H (Icc 0 r) := (hc.mono (fun t ht => ht.1)).sub hml
  have hHd : ∀ t ∈ Ioo 0 r, HasDerivAt H (-((t*Real.log t) • f t)) t := by
    intro t ht
    have hh := (hd t ht.1.le).sub ((Real.hasDerivAt_log ht.1.ne').smul (hFd t ht.1))
    convert! hh using 1
    rw [←hflux t ht.1.le]
    simp only [smul_smul,inv_mul_cancel₀ ht.1.ne',one_smul]
    module
  have hji : IntervalIntegrable (fun t => (t*Real.log t) • f t) volume 0 r :=
    ((Real.continuous_mul_log.continuousOn.smul hf).mono (fun t ht => ht.1)).intervalIntegrable_of_Icc hr.le
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le hHc hHd hji.neg
  simp only [H,F,intervalIntegral.integral_same,smul_zero,sub_zero,intervalIntegral.integral_neg] at hh
  have hki : IntervalIntegrable (fun t => Real.log r • (t • f t)) volume 0 r :=
    ((continuousOn_const.smul (continuousOn_id.smul hf)).mono (fun t ht => ht.1)).intervalIntegrable_of_Icc hr.le
  have hid : (∫ t in 0..r,(t*Real.log (r/t)) • f t) =
      Real.log r • F r-∫ t in 0..r,(t*Real.log t) • f t := by
    dsimp only [F]
    rw [←intervalIntegral.integral_smul,←intervalIntegral.integral_sub hki hji]
    apply intervalIntegral.integral_congr_Ioo_of_le hr.le
    intro t ht
    dsimp only
    rw [Real.log_div hr.ne' ht.1.ne']
    module
  rw [hid]
  dsimp only [F]
  have he : z r=z 0+(Real.log r • (∫ s in 0..r,s • f s)+
      -(∫ t in 0..r,(t*Real.log t) • f t)) := by
    rw [hh]
    abel
  simpa only [sub_eq_add_neg] using he

end PlanarRadial

#print axioms PlanarRadial.radial_vector_flux
#print axioms PlanarRadial.radial_vector_volterra
