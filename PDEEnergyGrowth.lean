import PDEEnergyActualBounds
import PdeEnergyClassicalEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace PlanarPDE.EnergyGrowth
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The original energy-to-maximum estimate for arbitrary positive classical
solutions. The only quantitative input is p times the actual cross energy. -/
theorem actual_pde_energy_maximum_growth (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    {E0 : ℝ} (hE0 : 0 < E0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p q : ℝ} (s : Solution D p q),
      2 ≤ p → p ≤ q →
      p*(∫ x in D.region, ⟪DeGiorgi.smoothGradField s.u x,
        DeGiorgi.smoothGradField s.v x⟫_ℝ) ≤ E0 →
      peak D s.u ≤ C ∧
        peak D s.v ≤ C*(1+Real.log ((q+1)/(p+1))/p) := by
  obtain ⟨C,hC,hbound⟩ := actual_energy_maximum_growth D hg hE0
  refine ⟨C,hC,?_⟩
  intro p q s hp hpq hE
  have hp0 : 0 < p := by linarith
  have hi := classical_solution_energy_identity D hg (by linarith : 1 < p)
    (by linarith : 1 < q) s
  have hEv : (∫ x in D.region, (s.v x)^(p+1)) ≤ E0/p := by
    apply (le_div_iff₀ hp0).mpr
    rw [← hi.2.2.2.1]
    simpa only [mul_comm] using hE
  have hEu : (∫ x in D.region, (s.u x)^(q+1)) ≤ E0/p :=
    hi.2.2.2.2 ▸ hEv
  exact hbound s hp hpq hEu hEv

end PlanarPDE.EnergyGrowth
