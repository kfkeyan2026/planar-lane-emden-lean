import RadialWeakODE

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Topology

namespace PlanarRadial

/-- A C1/locally absolutely continuous regular solution has the Volterra
identity even for merely locally integrable, discontinuous forcing. -/
theorem half_line_radial_volterra {z dz f : ℝ → ℝ}
    (hz : ∀ r ≥ 0, AbsolutelyContinuousOnInterval z 0 r)
    (hdz : ∀ r ≥ 0, AbsolutelyContinuousOnInterval dz 0 r)
    (hf : LocallyIntegrableOn f (Ici 0))
    (hd : ∀ t > 0, HasDerivAt z (dz t) t)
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
    have hh := (hd t ht.1).sub ((Real.hasDerivAt_mul_log ht.1.ne').mul (htde ht.1))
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

variable {n : ℕ}

theorem half_line_vector_flux_volterra {z dz f : ℝ → (Fin n → ℝ)}
    (hz : ContDiffOn ℝ 1 z (Ici 0))
    (hdz : ∀ i r, 0 ≤ r → AbsolutelyContinuousOnInterval (fun t => dz t i) 0 r)
    (hf : LocallyIntegrableOn f (Ici 0))
    (hd : ∀ t > 0, HasDerivAt z (dz t) t)
    (hde : ∀ i, ∀ᵐ t : ℝ, 0<t → HasDerivAt (fun t => dz t i) (f t i-dz t i/t) t) :
    (∀ r ≥ 0, r • deriv z r=∫ t in 0..r,t • f t) ∧
    (∀ r > 0, z r=z 0+∫ t in 0..r,(t*Real.log (r/t)) • f t) := by
  have hfi (r : ℝ) (hr : 0 ≤ r) : IntervalIntegrable f volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr]
    exact (hf.integrableOn_compact_subset (fun t (ht : t ∈ Icc 0 r) => ht.1)
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hdcomp (i : Fin n) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun t => z t i) (dz t i) t := hasDerivAt_pi.mp (hd t ht) i
  constructor
  · intro r hr
    by_cases hr0 : r=0
    · simp [hr0]
    have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    rw [(hd r hrp).deriv]
    ext i
    have hi : IntervalIntegrable (fun t => t • f t) volume 0 r :=
      (hfi r hr).continuousOn_smul continuousOn_id
    have he := (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm hi
    change (∫ t in 0..r,t*f t i) = (∫ t in 0..r,t • f t) i at he
    change r*dz r i = (∫ t in 0..r,t • f t) i
    rw [←he]
    exact weak_radial_flux (hdz i) (hde i) hr
  · intro r hr
    ext i
    have hi : IntervalIntegrable (fun t => (t*Real.log (r/t)) • f t) volume 0 r :=
      (hfi r hr.le).continuousOn_smul (radial_log_kernel_continuous hr).continuousOn
    have he := (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm hi
    change (∫ t in 0..r,(t*Real.log (r/t))*f t i) = (∫ t in 0..r,(t*Real.log (r/t)) • f t) i at he
    have hzcomp (R : ℝ) (hR : 0 ≤ R) :
        AbsolutelyContinuousOnInterval (fun t => z t i) 0 R := by
      apply ContDiffOn.absolutelyContinuousOnInterval
      have hc : ContDiffOn ℝ 1 (fun t => z t i) (Ici 0) :=
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn hz
      exact hc.mono (by rw [uIcc_of_le hR]; exact fun t ht => ht.1)
    have hfcomp : LocallyIntegrableOn (fun t => f t i) (Ici 0) :=
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).locallyIntegrableOn_comp hf
    change z r i=z 0 i+(∫ t in 0..r,(t*Real.log (r/t)) • f t) i
    rw [←he]
    exact half_line_radial_volterra hzcomp (hdz i) hfcomp (hdcomp i) (hde i) hr

/-- The paper uses the sum of the component logarithmic norms. This estimate
relates that sum to bounds in the finite-dimensional sup norm, with an explicit
dimension factor rather than silently identifying the two norms. -/
theorem half_line_component_norm_bound {z dz : ℝ → (Fin n → ℝ)} {D F : ℝ}
    (hd : ∀ t > 0, HasDerivAt z (dz t) t)
    (hv : ∀ r ≥ 0, ‖z r‖/radialLogWeight r ≤ D)
    (hf : ∀ r ≥ 0, r*‖dz r‖ ≤ F) :
    (∑ i : Fin n, radialLogNorm (fun r => z r i)) ≤ n*(D+F) := by
  have hc (i : Fin n) : radialLogNorm (fun r => z r i) ≤ D+F := by
    have hvs : sSup ((fun r => ‖z r i‖/radialLogWeight r) '' Ici 0) ≤ D := by
      apply csSup_le (Set.Nonempty.image _ nonempty_Ici)
      rintro _ ⟨r,hr,rfl⟩
      exact (div_le_div_of_nonneg_right (norm_le_pi_norm (z r) i)
        (radialLogWeight_pos hr).le).trans (hv r hr)
    have hds : sSup ((fun r => r*‖deriv (fun r => z r i) r‖) '' Ici 0) ≤ F := by
      apply csSup_le (Set.Nonempty.image _ nonempty_Ici)
      rintro _ ⟨r,hr,rfl⟩
      change r*‖deriv (fun r => z r i) r‖ ≤ F
      by_cases hr0 : r=0
      · simpa only [hr0,zero_mul] using hf 0 le_rfl
      have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      rw [(hasDerivAt_pi.mp (hd r hrp) i).deriv]
      exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (dz r) i) hr).trans (hf r hr)
    exact add_le_add hvs hds
  calc
    _ ≤ ∑ _i : Fin n, (D+F) := Finset.sum_le_sum (fun i _ => hc i)
    _ = _ := by simp; ring

end PlanarRadial

#print axioms PlanarRadial.half_line_radial_volterra
#print axioms PlanarRadial.half_line_vector_flux_volterra
#print axioms PlanarRadial.half_line_component_norm_bound
