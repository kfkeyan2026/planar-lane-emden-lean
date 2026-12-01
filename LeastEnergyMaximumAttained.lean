import LeastEnergyMaximumFromEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarPDE.LeastEnergy
open Actual RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- All original maximum conclusions follow for every least solution once
the actual quotient-attaining solutions have been supplied. This helper
keeps that obligation explicit; the original wrapper must discharge it. -/
theorem least_energy_maximum_bounds_of_attainment (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (hatt : ∀p q : ℝ, ∀hp : 2 ≤ p, ∀hq : 2 ≤ q,
      ∃w : Solution D p q, solutionEnergy w = quotientEnergy D hg p q hp hq) :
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
  obtain ⟨E0,hE0,hbudget⟩ := actual_quotient_minimum_energy_bound D hg
  have henergy : ∀{p q : ℝ}, ∀u : Solution D p q,
      2 ≤ p → 2 ≤ q → IsLeastEnergy u → (min p q)*solutionEnergy u ≤ E0 := by
    intro p q u hp hq hu
    rw [least_energy_eq_quotient_of_attained D hg hp hq (hatt p q hp hq) u hu]
    exact hbudget p q hp hq
  obtain ⟨C,hC,hbounds⟩ := minimum_energy_ordered_peak_bounds D hg hE0
  refine ⟨C,hC,?_,?_⟩
  · intro p q u hp hq hu
    exact hbounds u hp hq (henergy u hp hq hu)
  · intro p q u hp hq hu
    exact minimum_energy_peak_sequence_consequences D hg hE0 u hp hq
      (fun n => henergy (u n) (hp n) (hq n) (hu n))

end PlanarPDE.LeastEnergy
