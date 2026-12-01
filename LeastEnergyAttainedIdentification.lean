import LeastEnergyEulerScaling

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
namespace PlanarPDE.LeastEnergy
open Actual GreenQuotient
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- Least energy among all original positive classical solutions on the same
domain and at the same exponents. -/
def IsLeastEnergy {D : Domain} {p q : ℝ} (u : Solution D p q) : Prop :=
  ∀v : Solution D p q, solutionEnergy u ≤ solutionEnergy v

theorem isLeastEnergy_of_energy_eq_quotient (D : Domain)
    (hg : ∀x∈frontier D.region, C4GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (u : Solution D p q)
    (he : solutionEnergy u = quotientEnergy D hg p q hp hq) : IsLeastEnergy u := by
  intro v
  rw [he]
  exact positive_solution_energy_lower D hg hp hq v

/-- Once a genuine Euler pair has been constructed, its actual rescaled
solution minimizes over every positive original solution. -/
theorem EulerDirichletPair.toSolution_isLeastEnergy (D : Domain)
    (hg : ∀x∈frontier D.region, C4GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hS : 0 < domainGreenQuotient D hg p q hp hq)
    (A : EulerDirichletPair D p q (domainGreenQuotient D hg p q hp hq)) :
    IsLeastEnergy (A.toSolution hp hq hS) := by
  apply isLeastEnergy_of_energy_eq_quotient D hg hp hq
  exact A.toSolution_energy hg hp hq hS

/-- All least-energy solutions share the exact quotient energy when one
actual solution attaining that value is supplied. Attainment itself is a
separate theorem and is not asserted by this identification lemma. -/
theorem least_energy_eq_quotient_of_attained (D : Domain)
    (hg : ∀x∈frontier D.region, C4GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hatt : ∃w : Solution D p q, solutionEnergy w = quotientEnergy D hg p q hp hq)
    (u : Solution D p q) (hu : IsLeastEnergy u) :
    solutionEnergy u = quotientEnergy D hg p q hp hq := by
  obtain ⟨w,hw⟩ := hatt
  apply le_antisymm
  · exact (hu w).trans_eq hw
  · exact positive_solution_energy_lower D hg hp hq u

/-- The quantitative conclusions transfer to any actual solution with the
proved quotient-energy identity. No new exponent threshold or ratio bound
is introduced by this final algebraic transfer. -/
theorem solution_energy_quantitative_of_quotient (D : Domain)
    (hg : ∀x∈frontier D.region, C4GraphBoundaryAt D.region x) :
    ∃C : ℝ, 0 < C ∧ ∀p q : ℝ, ∀hp : 2 ≤ p, ∀hq : 2 ≤ q,
      ∀u : Solution D p q,
      solutionEnergy u = quotientEnergy D hg p q hp hq →
      (min p q)*solutionEnergy u ≤ C ∧
        |(2*p*q/(p+q))*solutionEnergy u-8*Real.pi*Real.exp 1| ≤
          C*Real.log (min p q)/(min p q) := by
  obtain ⟨C0,hC0,hmin⟩ := actual_quotient_minimum_energy_bound D hg
  obtain ⟨C1,hC1,hrate⟩ := actual_quotient_energy_value_budget D hg
  refine ⟨C0+C1,by positivity,?_⟩
  intro p q hp hq u he
  rw [he]
  refine ⟨(hmin p q hp hq).trans (by linarith),?_⟩
  apply (hrate p q hp hq).trans
  have hh := mul_le_mul_of_nonneg_right (show C1 ≤ C0+C1 by linarith)
    (log_minimum_rate_bounds (le_min hp hq)).1
  simpa only [mul_div_assoc] using hh

end PlanarPDE.LeastEnergy
