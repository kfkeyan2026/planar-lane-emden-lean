import LeastEnergyOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory
namespace PlanarPDE.LeastEnergy
open Actual GreenQuotient
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The literal Hamiltonian evaluated at an actual solution. -/
def solutionHamiltonian {D : Domain} {p q : ℝ} (w : Solution D p q) : ℝ :=
  solutionEnergy w - (∫ x in D.region, (w.u x)^(q+1))/(q+1) -
    (∫ x in D.region, (w.v x)^(p+1))/(p+1)

theorem actual_solution_hamiltonian_identity (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (w : Solution D p q) :
    solutionHamiltonian w = (1-1/(q+1)-1/(p+1))*solutionEnergy w := by
  obtain ⟨_,_,_,hEv,hvu⟩ := EnergyGrowth.classical_solution_energy_identity D hg
    (by linarith : 1 < p) (by linarith : 1 < q) w
  change solutionEnergy w = _ at hEv
  unfold solutionHamiltonian
  rw [←hvu,←hEv]
  ring

theorem actual_least_energy_iff_hamiltonian (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (w : Solution D p q) :
    IsLeastEnergy w ↔ ∀ z : Solution D p q, solutionHamiltonian w ≤ solutionHamiltonian z := by
  have hp3 : 1/(p+1) ≤ (1:ℝ)/3 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hq3 : 1/(q+1) ≤ (1:ℝ)/3 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hc : 0 < 1-1/(q+1)-1/(p+1) := by linarith
  unfold IsLeastEnergy
  constructor
  · intro h z
    rw [actual_solution_hamiltonian_identity D hg hp hq,
      actual_solution_hamiltonian_identity D hg hp hq]
    exact mul_le_mul_of_nonneg_left (h z) hc.le
  · intro h z
    have hz := h z
    rw [actual_solution_hamiltonian_identity D hg hp hq,
      actual_solution_hamiltonian_identity D hg hp hq] at hz
    nlinarith

theorem original_least_energy_hamiltonian_exists (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) (p q : ℝ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ w : Solution D p q, solutionEnergy w = quotientEnergy D hg p q hp hq ∧
      ∀ z : Solution D p q, solutionHamiltonian w ≤ solutionHamiltonian z := by
  obtain ⟨w,he,hw,_⟩ := actual_least_solution_exists D hg hconn p q hp hq
  exact ⟨w,he,(actual_least_energy_iff_hamiltonian D hg hp hq w).mp hw⟩

end PlanarPDE.LeastEnergy
