import LeastEnergyOriginalExistence
import LeastEnergyMaximumAttained

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarPDE.LeastEnergy
open Actual RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The complete original least-energy maximum corollary. Actual existence
and equality of all least energies with the Green quotient energy are
proved upstream and supplied internally; no attaining solution is assumed. -/
theorem original_least_energy_maximum_bounds (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) :
    ∃C : ℝ, 1 ≤ C ∧
      (∀ {p q : ℝ} (u : Solution D p q), 2 ≤ p → 2 ≤ q → IsLeastEnergy u →
        (p ≤ q → peak D u.u ≤ C ∧ peak D u.v ≤ C*(1+Real.log ((q+1)/(p+1))/p)) ∧
        (q ≤ p → peak D u.v ≤ C ∧ peak D u.u ≤ C*(1+Real.log ((p+1)/(q+1))/q))) ∧
      (∀ {p q : ℕ → ℝ} (u : ∀n, Solution D (p n) (q n)),
        (∀n, 2 ≤ p n) → (∀n, 2 ≤ q n) → (∀n, IsLeastEnergy (u n)) →
        (Asymptotics.IsBigO atTop (fun n => Real.log (max (p n) (q n)))
          (fun n => min (p n) (q n)) →
          ∃B : ℝ, 0 < B ∧ ∀n, peak D (u n).u ≤ B ∧ peak D (u n).v ≤ B) ∧
        (Tendsto p atTop atTop → Tendsto q atTop atTop →
          Tendsto (fun n => q n/p n) atTop atTop →
          Tendsto (fun n => peak D (u n).u) atTop (𝓝 1)) ∧
        (Tendsto p atTop atTop → Tendsto q atTop atTop →
          Tendsto (fun n => q n/p n) atTop (𝓝 0) →
          Tendsto (fun n => peak D (u n).v) atTop (𝓝 1))) := by
  apply least_energy_maximum_bounds_of_attainment D hg
  intro p q hp hq
  obtain ⟨w,he,_hmin,_hall⟩ := actual_least_solution_exists D hg hconn p q hp hq
  exact ⟨w,he⟩

end PlanarPDE.LeastEnergy
