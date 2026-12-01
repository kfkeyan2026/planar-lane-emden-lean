import RadialHalfLineODE
import Mathlib.Analysis.Calculus.FDeriv.Measurable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Topology

namespace PlanarRadial

/-- Measurability of the actual source follows from the a.e. ODE. This avoids
imposing continuity or separate measurability on the matrix coefficient. -/
theorem weak_source_measurable {n : ℕ} {z dz f : ℝ → (Fin n → ℝ)}
    (hd : ∀ t > 0, HasDerivAt z (dz t) t)
    (hde : ∀ i, ∀ᵐ t : ℝ, 0<t → HasDerivAt (fun t => dz t i) (f t i-dz t i/t) t) :
    AEStronglyMeasurable f (volume.restrict (Ici 0)) := by
  have hmeas : Measurable (fun t : ℝ => deriv dz t+t⁻¹ • deriv z t) :=
    (measurable_deriv dz).add (measurable_id.inv.smul (measurable_deriv z))
  apply hmeas.aestronglyMeasurable.congr
  have hdea : ∀ᵐ t : ℝ, ∀ i, 0<t → HasDerivAt (fun t => dz t i) (f t i-dz t i/t) t :=
    ae_all_iff.mpr hde
  filter_upwards [ae_restrict_mem measurableSet_Ici,ae_restrict_of_ae hdea,
    ae_restrict_of_ae (volume.ae_ne (0:ℝ))] with t ht hdt htn
  have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm htn)
  have hdv : HasDerivAt dz (f t-t⁻¹ • dz t) t := by
    apply hasDerivAt_pi.mpr
    intro i
    convert! hdt i htp using 1
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [hdv.deriv,(hd t htp).deriv]
  abel

theorem locally_integrable_of_locally_bounded {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : AEStronglyMeasurable f (volume.restrict (Ici 0)))
    (hbound : ∀ R ≥ 0, ∃ M : ℝ, ∀ t ∈ Icc 0 R, ‖f t‖ ≤ M) :
    LocallyIntegrableOn f (Ici 0) := by
  intro x hx
  have hR : 0 ≤ x+1 := by change 0 ≤ x at hx; linarith
  obtain ⟨M,hM⟩ := hbound (x+1) hR
  refine ⟨Icc 0 (x+1),?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show x < x+1 by linarith))] with t ht htx
    exact ⟨ht,le_of_lt htx⟩
  · apply (integrableOn_const (s := Icc 0 (x+1)) (C := M)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).mono'
      (hf.mono_set (fun t ht => ht.1))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hM t ht

theorem weak_source_locally_integrable {n : ℕ} {z dz f : ℝ → (Fin n → ℝ)}
    (hd : ∀ t > 0, HasDerivAt z (dz t) t)
    (hde : ∀ i, ∀ᵐ t : ℝ, 0<t → HasDerivAt (fun t => dz t i) (f t i-dz t i/t) t)
    (hbound : ∀ R ≥ 0, ∃ M : ℝ, ∀ t ∈ Icc 0 R, ‖f t‖ ≤ M) :
    LocallyIntegrableOn f (Ici 0) :=
  locally_integrable_of_locally_bounded (weak_source_measurable hd hde) hbound

end PlanarRadial

#print axioms PlanarRadial.weak_source_measurable
#print axioms PlanarRadial.locally_integrable_of_locally_bounded
#print axioms PlanarRadial.weak_source_locally_integrable
