import PDEEnergyActualConsequences

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace PlanarPDE.EnergyGrowth
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- Original Proposition `pde-energy-maximum-growth`, including all its
sequence consequences. The constant depends only on the fixed domain and
energy budget. Every solution and both exponents are chosen afterwards.

The proof uses the actual Newton-potential comparison and optimized Hölder
interpolation in place of the manuscript's sharper layer-cake constant.
No Green, entropy, maximum, or sequence estimate is an input. -/
theorem original_pde_energy_maximum_growth (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    {E0 : ℝ} (hE0 : 0 < E0) :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ {p q : ℝ} (s : Solution D p q), 2 ≤ p → p ≤ q →
        p*(∫ x in D.region, ⟪DeGiorgi.smoothGradField s.u x,
          DeGiorgi.smoothGradField s.v x⟫_ℝ) ≤ E0 →
        peak D s.u ≤ C ∧
          peak D s.v ≤ C*(1+Real.log ((q+1)/(p+1))/p)) ∧
      (∀ {p q : ℕ → ℝ} (s : ∀ n, Solution D (p n) (q n)),
        (∀ n, 2 ≤ p n) → (∀ n, p n ≤ q n) →
        (∀ n, p n*(∫ x in D.region,
          ⟪DeGiorgi.smoothGradField (s n).u x,
            DeGiorgi.smoothGradField (s n).v x⟫_ℝ) ≤ E0) →
        (Tendsto p atTop atTop → Tendsto q atTop atTop →
          Tendsto (fun n => q n/p n) atTop atTop →
          Tendsto (fun n => peak D (s n).u) atTop (𝓝 1)) ∧
        (Tendsto (fun n => peak D (s n).v) atTop atTop →
          Tendsto (fun n => Real.log ((q n+1)/(p n+1))/p n) atTop atTop) ∧
        (Asymptotics.IsBigO atTop (fun n => Real.log ((q n+1)/(p n+1))) p →
          ∃ B : ℝ, 0 < B ∧ ∀ n,
            peak D (s n).u ≤ B ∧ peak D (s n).v ≤ B)) := by
  obtain ⟨C,hC,hbound⟩ := actual_pde_energy_maximum_growth D hg hE0
  refine ⟨C,hC,hbound,?_⟩
  intro p q s hp2 hpq hE
  exact actual_energy_sequence_consequences D hg hE0 s hp2 hpq hE

end PlanarPDE.EnergyGrowth
