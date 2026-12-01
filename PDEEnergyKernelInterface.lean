import PdeEnergyLogKernelLp
import PdeEnergyActualPotential
import PDEEnergyDensityBudget

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.EnergyGrowth

/-- The actual logarithmic kernel meets Hölder's hypotheses, including
measurability and finite Ls norm at its pole. -/
theorem logarithmic_kernel_holder_data {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set Plane) (x : Plane) (s : ℝ), 2 ≤ s →
      MeasurableSet Ω → Ω ⊆ ball x R →
      (0 ≤ᵐ[volume.restrict Ω] fun y => Real.log (R/‖x-y‖)) ∧
      MemLp (fun y => Real.log (R/‖x-y‖)) (ENNReal.ofReal s) (volume.restrict Ω) ∧
      (∫ y in Ω, (Real.log (R/‖x-y‖))^s)^(1/s) ≤ C*s := by
  obtain ⟨C,hC,hkernel⟩ := logarithmic_kernel_lp_bound hR
  refine ⟨C,hC,?_⟩
  intro Ω x s hs hΩ hsub
  obtain ⟨hi,hb⟩ := hkernel Ω x s hs hΩ hsub
  have hn : 0 ≤ᵐ[volume.restrict Ω] fun y => Real.log (R/‖x-y‖) := by
    filter_upwards [ae_restrict_mem hΩ] with y hy
    apply logarithmic_kernel_nonneg hR
    have hh := hsub hy
    have hh' : ‖x-y‖ < R := by simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using hh
    exact hh'.le
  have hm : AEStronglyMeasurable (fun y : Plane => Real.log (R/‖x-y‖))
      (volume.restrict Ω) :=
    (Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable
  have hinorm : Integrable (fun y : Plane => ‖Real.log (R/‖x-y‖)‖^s)
      (volume.restrict Ω) := by
    apply hi.congr
    filter_upwards [hn] with y hy
    rw [Real.norm_of_nonneg hy]
  have hLp : MemLp (fun y : Plane => Real.log (R/‖x-y‖)) (ENNReal.ofReal s)
      (volume.restrict Ω) := by
    apply (integrable_norm_rpow_iff hm (by simp [show 0 < s by linarith]) (by simp)).mp
    simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ s)] using hinorm
  exact ⟨hn,hLp,hb⟩

/-- The physical factor 1/(2π) is retained when the true PDE potential
is written with the raw logarithmic kernel used in the Ls estimates. -/
theorem actual_solution_raw_potential_bound (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region, RadialPower.ProjectionBoundaryRegularity.ClassicalBridge.C4GraphBoundaryAt D.region x) :
    ∃ R : ℝ, 0 < R ∧
      (∀ x ∈ closure D.region, ∀ y ∈ closure D.region, ‖x-y‖ < R) ∧
      ∀ {p q : ℝ}, 1 < p → 1 < q → ∀ s : PlanarPDE.Solution D p q,
      ∀ x ∈ closure D.region,
        s.u x ≤ (∫ y in D.region, Real.log (R/‖x-y‖)*(s.v y)^p)/(2*Real.pi) ∧
        s.v x ≤ (∫ y in D.region, Real.log (R/‖x-y‖)*(s.u y)^q)/(2*Real.pi) := by
  obtain ⟨R,hR,hdiam,hsol⟩ := actual_solution_logarithmic_potential_bound D hg
  refine ⟨R,hR,hdiam,?_⟩
  intro p q hp hq s x hx
  have he (f : Plane → ℝ) :
      (∫ y in D.region, (Real.log (R/‖x-y‖)/(2*Real.pi))*f y) =
      (∫ y in D.region, Real.log (R/‖x-y‖)*f y)/(2*Real.pi) := by
    simp_rw [div_mul_eq_mul_div]
    exact integral_div _ _
  have hh := hsol hp hq s x hx
  exact ⟨(he (fun y => (s.v y)^p)) ▸ hh.1.2, (he (fun y => (s.u y)^q)) ▸ hh.2.2⟩

end PlanarPDE.EnergyGrowth
