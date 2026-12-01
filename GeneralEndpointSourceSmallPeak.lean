import OwnMassGreenEnergyWindow
import PDEEnergyGrowth
import PDEEnergyPeakLimit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.GeneralEndpointSource
open EnergyGrowth OwnMassGreen CommonConcentration LeastEnergy.Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The actual endpoint small peak tends to one from the harmonic-energy
normalization alone. The larger peak is not assumed bounded. -/
theorem actual_small_peak_endpoint (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (hp : ∀n,2≤p n) (hq : ∀n,2≤q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    (hEt : Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1)))
    (hr : Tendsto (fun n=>q n/p n) atTop atTop) :
    Tendsto (fun n=>peak D (Z n).u) atTop (𝓝 1) := by
  have horder : ∀ᶠn in atTop,p n≤q n := by
    filter_upwards [hr.eventually_ge_atTop 1] with n hn
    exact (one_le_div (by linarith [hp n] : 0<p n)).mp hn
  obtain ⟨c,C,_hc,hC,hwindow⟩ := actual_ordered_energy_window D hg p q hp hq horder Z hEt
  obtain ⟨B,hB,hbound⟩ := actual_pde_energy_maximum_growth D hg hC
  apply first_peak_tendsto_one_from_growth D hg Z hpt hqt hr hB
  filter_upwards [horder,hwindow] with n hn hEn
  apply (hbound (Z n) (hp n) hn ?_).2
  have he := (le_div_iff₀ (by linarith [hp n] : 0<p n)).mp hEn.2
  simpa only [solutionEnergy,mul_comm] using he

end PlanarPDE.GeneralEndpointSource
