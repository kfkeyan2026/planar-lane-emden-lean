import DiskAllPathEnergyBridge
import PDEEnergyDensityBudget

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace PlanarPDE.DiskAllPath
open LeastEnergy.Actual EnergyGrowth

/-- The two literal source masses of the same disk solution are uniformly
bounded by C/min(p,q), without an exponent-ordering premise. -/
theorem actual_disk_source_mass_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : ℝ, 2 ≤ p → 2 ≤ q →
      ∀ S : Solution unitDisk p q,
        (∫ x in unitDisk.region, (S.u x)^q) ≤ C/(min p q) ∧
        (∫ x in unitDisk.region, (S.v x)^p) ≤ C/(min p q) := by
  obtain ⟨E0,hE0,hE⟩ := actual_disk_energy_quantitative
  let μ := volume.restrict unitDisk.region
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (unitDisk.compact.isBounded.subset subset_closure).measure_lt_top.ne
  let C := max (μ.real univ) 1 * max E0 1 * Real.exp 1
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro p q hp hq S
  have hm : 2 ≤ min p q := le_min hp hq
  have hm0 : 0 < min p q := by linarith
  have hES : solutionEnergy S ≤ E0/(min p q) :=
    (le_div_iff₀ hm0).mpr (by nlinarith [(hE p q hp hq S).1])
  obtain ⟨_,_,_,hEv,hvu⟩ := classical_solution_energy_identity unitDisk disk_C4_graph
    (by linarith : 1 < p) (by linarith : 1 < q) S
  change solutionEnergy S = _ at hEv
  have hEu : (∫ x in unitDisk.region, (S.u x)^(q+1)) ≤ E0/(min p q) := by
    rw [←hvu,←hEv]
    exact hES
  have hEV : (∫ x in unitDisk.region, (S.v x)^(p+1)) ≤ E0/(min p q) := by
    rw [←hEv]
    exact hES
  have supply (w : Plane → ℝ) (hw : ContinuousOn w (closure unitDisk.region))
      (hpos : ∀ x ∈ unitDisk.region, 0 < w x) :
      AEStronglyMeasurable w μ ∧ (0 ≤ᵐ[μ] w) ∧
      (∀ᵐ x ∂μ, w x ≤ peak unitDisk w) := by
    refine ⟨(hw.mono subset_closure).aestronglyMeasurable unitDisk.isOpen.measurableSet,?_,?_⟩
    · filter_upwards [ae_restrict_mem unitDisk.isOpen.measurableSet] with x hx
      exact (hpos x hx).le
    · filter_upwards [ae_restrict_mem unitDisk.isOpen.measurableSet] with x hx
      exact le_peak unitDisk hw (subset_closure hx)
  obtain ⟨hu,hu0,huB⟩ := supply S.u S.continuous_u S.positive_u
  obtain ⟨hv,hv0,hvB⟩ := supply S.v S.continuous_v S.positive_v
  exact ⟨source_mass_energy_budget hm (min_le_right p q) hE0 hu hu0 huB hEu,
    source_mass_energy_budget hm (min_le_left p q) hE0 hv hv0 hvB hEV⟩

end PlanarPDE.DiskAllPath
