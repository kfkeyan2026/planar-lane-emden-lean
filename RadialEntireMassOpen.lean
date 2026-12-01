import RadialEntireMassTail
import RadialShootingParameterEstimates
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace RadialShooting

theorem radial_mass_continuous_parameter {w : ℝ → ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hcr : ∀ s, ContinuousOn (w s) (Ici 0))
    (hcs : ∀ r ≥ 0, Continuous (fun s => w s r))
    (hupper : ∀ s₀, ∃ A : ℝ, ∀ᶠ s in 𝓝 s₀, ∀ r ≥ 0, w s r ≤ A) :
    Continuous (fun s => radialMass (fun r => Real.exp (w s r)) R) := by
  apply continuous_iff_continuousAt.mpr
  intro s₀
  obtain ⟨A,hA⟩ := hupper s₀
  change ContinuousAt (fun s => ∫ r in 0..R,r*Real.exp (w s r)) s₀
  apply intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun r => r*Real.exp A)
  · apply Filter.Eventually.of_forall
    intro s
    have hc : ContinuousOn (fun r => r*Real.exp (w s r)) (Ici 0) :=
      continuousOn_id.mul (Real.continuous_exp.comp_continuousOn (hcr s))
    rw [uIoc_of_le hR]
    exact (hc.mono (fun r hr => hr.1.le)).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hA] with s hs
    apply Filter.Eventually.of_forall
    intro r hr
    rw [uIoc_of_le hR] at hr
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr.1.le (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hs r hr.1.le)) hr.1.le
  · exact (continuous_id.mul continuous_const).intervalIntegrable _ _
  · apply Filter.Eventually.of_forall
    intro r hr
    rw [uIoc_of_le hR] at hr
    exact (continuous_const.mul (Real.continuous_exp.comp (hcs r hr.1.le))).continuousAt

theorem solution_family_flux_continuous (family : ∀ s, Solution s) {R : ℝ} (hR : 0 ≤ R) :
    Continuous (fun s => radialMass (fun r => Real.exp ((family s).v r)) R) ∧
    Continuous (fun s => radialMass (fun r => Real.exp ((family s).u r)) R) := by
  constructor
  · apply radial_mass_continuous_parameter hR (fun s => (family s).equation_v.continuous)
      (fun r hr => (solution_family_continuous family hr).2)
    intro s₀
    exact ⟨0,Filter.Eventually.of_forall (fun s r hr => ((family s).decrease_and_tendsto.2.2.1 r hr).2)⟩
  · apply radial_mass_continuous_parameter hR (fun s => (family s).equation_u.continuous)
      (fun r hr => (solution_family_continuous family hr).1)
    intro s₀
    refine ⟨s₀+1,?_⟩
    filter_upwards [Iic_mem_nhds (show s₀<s₀+1 by linarith)] with s hs
    intro r hr
    exact ((family s).decrease_and_tendsto.2.2.1 r hr).1.trans hs

theorem finite_mass_parameters_isOpen (family : ∀ s, Solution s) :
    IsOpen (finiteMassParameters family) := by
  rw [isOpen_iff_mem_nhds]
  intro s hs
  obtain ⟨R,hR,hu,hv⟩ := (family s).finite_mass_iff_fluxes.mp hs
  have hc := solution_family_flux_continuous family hR.le
  have heU := hc.1.continuousAt.eventually (eventually_gt_nhds hu)
  have heV := hc.2.continuousAt.eventually (eventually_gt_nhds hv)
  filter_upwards [heU,heV] with t htU htV
  exact (family t).finite_mass_of_fluxes hR htU htV

end RadialShooting

#print axioms RadialShooting.radial_mass_continuous_parameter
#print axioms RadialShooting.solution_family_flux_continuous
#print axioms RadialShooting.finite_mass_parameters_isOpen
