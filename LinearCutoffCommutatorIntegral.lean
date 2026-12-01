import LinearFixedCutoffDerivatives

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem cutoffCommutator_continuous {χ T : Plane→ℝ}
    (hχ : ContDiff ℝ 2 χ) (hT : ContDiff ℝ 1 T) :
    Continuous (cutoffCommutator χ T) := by
  have hDχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by norm_num)
  have hDT : Continuous (fderiv ℝ T) := hT.continuous_fderiv (by norm_num)
  have hL : Continuous (Laplacian.laplacian χ) :=
    continuous_iff_continuousAt.mpr (fun x=>hχ.contDiffAt.continuousAt_laplacian)
  have hg : Continuous (gradient χ) := by
    unfold gradient
    fun_prop
  unfold cutoffCommutator
  fun_prop

/-- An actual annular bound is integrated only after integrability is proved.
The cutoff constant is chosen before the centre and the two functions. -/
theorem fixed_cutoff_commutator_integral {Ω : Set Plane}
    (hb : Bornology.IsBounded Ω) {χ : Plane→ℝ} (hχ : ContDiff ℝ 2 χ)
    {d R : ℝ} (hin : ∀y,‖y‖<d→χ y=1) (hout : ∀y,R≤‖y‖→χ y=0) :
    ∃ K : ℝ, 0<K ∧ ∀ (ξ : Plane) (Tu Tv : Plane→ℝ) (H : ℝ),
      ContDiff ℝ 1 Tu → ContDiff ℝ 1 Tv → 0≤H →
      (∀x, d≤‖x-ξ‖ → ‖x-ξ‖≤R →
        |Tu x|+|Tv x|+‖fderiv ℝ Tu x‖+‖fderiv ℝ Tv x‖≤H) →
      IntegrableOn (fun x=>|cutoffCommutator (fun y=>χ (y-ξ)) Tu x|+
        |cutoffCommutator (fun y=>χ (y-ξ)) Tv x|) Ω ∧
      (∫x in Ω,|cutoffCommutator (fun y=>χ (y-ξ)) Tu x|+
        |cutoffCommutator (fun y=>χ (y-ξ)) Tv x|) ≤ K*H := by
  obtain ⟨A,hA,hbound⟩ := fixed_cutoff_derivatives_uniform hχ R
  refine ⟨((volume Ω).toReal+1)*A,by positivity,?_⟩
  intro ξ Tu Tv H hu hv hH hann
  have hc : ContDiff ℝ 2 (fun y=>χ (y-ξ)) :=
    hχ.comp (contDiff_id.sub contDiff_const)
  have hcont : Continuous (fun x=>|cutoffCommutator (fun y=>χ (y-ξ)) Tu x|+
      |cutoffCommutator (fun y=>χ (y-ξ)) Tv x|) :=
    (cutoffCommutator_continuous hc hu).abs.add
      (cutoffCommutator_continuous hc hv).abs
  have hi : IntegrableOn (fun x=>|cutoffCommutator (fun y=>χ (y-ξ)) Tu x|+
      |cutoffCommutator (fun y=>χ (y-ξ)) Tv x|) Ω :=
    (hcont.locallyIntegrable.integrableOn_isCompact hb.isCompact_closure).mono_set subset_closure
  have hp (x : Plane) : |cutoffCommutator (fun y=>χ (y-ξ)) Tu x|+
      |cutoffCommutator (fun y=>χ (y-ξ)) Tv x|≤A*H := by
    by_cases hh : ‖x-ξ‖<d ∨ R<‖x-ξ‖
    · rw [fixed_cutoff_commutator_zero hin hout ξ x hh Tu,
        fixed_cutoff_commutator_zero hin hout ξ x hh Tv]
      simpa using mul_nonneg hA.le hH
    · push Not at hh
      exact cutoffCommutator_pair_bound _ Tu Tv x (hbound ξ x hh.2)
        (hann x hh.1 hh.2)
  refine ⟨hi,?_⟩
  have hic : IntegrableOn (fun _ : Plane=>A*H) Ω := integrableOn_const hb.measure_lt_top.ne
  calc
    _ ≤ ∫_x in Ω,A*H := integral_mono hi hic hp
    _ = (volume Ω).toReal*(A*H) := by
      rw [integral_const,measureReal_restrict_apply_univ]
      rfl
    _ ≤ ((volume Ω).toReal+1)*A*H := by nlinarith [mul_nonneg hA.le hH]

end RadialPower.ProjectedLinear
#print axioms RadialPower.ProjectedLinear.cutoffCommutator_continuous
#print axioms RadialPower.ProjectedLinear.fixed_cutoff_commutator_integral

