import FiniteExpansionCorrectorBounds

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

theorem base_energy_moment_integrable (d : ComplexPotentialData) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀r≥0,|d.base r| ≤ C*radialLogWeight r) :
    IntegrableOn (fun r => r*(Real.exp (d.base r)*d.base r)) (Ioi 0) := by
  have hi := d.polynomial_source_integrable hC hb 1
  have hc := ((Real.continuous_exp.comp_continuousOn d.base_continuous).mul
    d.base_continuous).mono Ioi_subset_Ici_self
  apply (radial_source_moments_integrable (hc.aestronglyMeasurable measurableSet_Ioi) ?_).1
  simpa only [pow_one,Real.norm_eq_abs,Pi.mul_apply,Function.comp_apply,
    abs_mul,abs_of_pos (Real.exp_pos _),mul_assoc] using hi

/-- The actual two logarithmic-energy moments exist absolutely, without
assuming any large-ratio estimate for their values. -/
theorem actual_profile_energy_moments_integrable {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) :
    IntegrableOn (fun r => r*(Real.exp (sol.u r)*sol.u r)) (Ioi 0) ∧
      IntegrableOn (fun r => r*(Real.exp (sol.v r)*sol.v r)) (Ioi 0) := by
  obtain ⟨C,hC,hb⟩ := sol.profile_logarithmic_bound hs
  constructor
  · exact base_energy_moment_integrable (sol.complexPotentialDataU hs) hC.le
      (fun r hr => (le_add_of_nonneg_right (abs_nonneg (sol.v r))).trans (hb r hr))
  · exact base_energy_moment_integrable (sol.complexPotentialDataV hs) hC.le
      (fun r hr => (le_add_of_nonneg_left (abs_nonneg (sol.u r))).trans (hb r hr))

end RadialShooting.LargeRatioCorrector
