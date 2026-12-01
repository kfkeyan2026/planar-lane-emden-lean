import LeastEnergyActualPositiveQuotient
import LeastEnergyLogTransfer
import LeastEnergyExponentBudget
import LeastEnergyExponentialBudget

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.LeastEnergy
open GreenQuotient Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The genuine variational quotient value raised to the actual energy
exponent. This definition does not assert that its infimum is attained. -/
def quotientEnergy (D : Domain)
    (hg : ∀x∈frontier D.region, C4GraphBoundaryAt D.region x)
    (p q : ℝ) (hp : 2 ≤ p) (hq : 2 ≤ q) : ℝ :=
  (domainGreenQuotient D hg p q hp hq)^(1/(1-(1/(p+1)+1/(q+1))))

theorem actual_quotient_energy_log_budget (D : Domain)
    (hg : ∀x∈frontier D.region, C4GraphBoundaryAt D.region x) :
    ∃C : ℝ, 0 < C ∧ ∀p q : ℝ, ∀hp : 2 ≤ p, ∀hq : 2 ≤ q,
      |Real.log ((2*p*q/(p+q))*quotientEnergy D hg p q hp hq/(8*Real.pi*Real.exp 1))| ≤
        C*Real.log (min p q)/(min p q) := by
  obtain ⟨C,hC,hbudget,_⟩ := original_green_quotient_quantitative D hg
  obtain ⟨K,hK,htransfer⟩ := quotient_log_budget_to_energy
    (by positivity : 0 < 4*Real.pi*Real.exp 1) hC.le
  let B := 2*(1/Real.log 2+2)
  have hB : 0 < B := by
    have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [B]
    positivity
  refine ⟨K*B,mul_pos hK hB,?_⟩
  intro p q hp hq
  obtain ⟨hσ,hσu⟩ := exponent_sigma_bounds hp hq
  obtain ⟨hP,hlo,hup⟩ := harmonic_exponent_normalization hp hq
  have hh := htransfer hσ hσu hP (hbudget p q hp hq).1 hlo hup (hbudget p q hp hq).2
  have he : 2*(4*Real.pi*Real.exp 1) = 8*Real.pi*Real.exp 1 := by ring
  rw [he] at hh
  change |Real.log ((2*p*q/(p+q))*quotientEnergy D hg p q hp hq/(8*Real.pi*Real.exp 1))| ≤ _ at hh
  apply hh.trans
  have hrate := mul_le_mul_of_nonneg_left (sigma_log_le_minimum_rate hp hq) hK.le
  dsimp [B]
  convert hrate using 1 <;> ring

/-- The normalized actual quotient energy has the full original quantitative
rate, uniformly over all p,q≥2 and with no ratio restriction. -/
theorem actual_quotient_energy_value_budget (D : Domain)
    (hg : ∀x∈frontier D.region, C4GraphBoundaryAt D.region x) :
    ∃C : ℝ, 0 < C ∧ ∀p q : ℝ, ∀hp : 2 ≤ p, ∀hq : 2 ≤ q,
      |(2*p*q/(p+q))*quotientEnergy D hg p q hp hq-8*Real.pi*Real.exp 1| ≤
        C*Real.log (min p q)/(min p q) := by
  obtain ⟨C,hC,hbudget⟩ := actual_quotient_energy_log_budget D hg
  obtain ⟨_C0,_hC0,hpos,_⟩ := original_green_quotient_quantitative D hg
  refine ⟨(8*Real.pi*Real.exp 1)*C*Real.exp C,by positivity,?_⟩
  intro p q hp hq
  obtain ⟨hr,hr1⟩ := log_minimum_rate_bounds (le_min hp hq)
  have hP := (harmonic_exponent_normalization hp hq).1
  have hQ : 0 < quotientEnergy D hg p q hp hq :=
    Real.rpow_pos_of_pos (hpos p q hp hq).1 _
  have hh := relative_log_error_to_value (mul_pos hP hQ)
    (by positivity : 0 < 8*Real.pi*Real.exp 1) hC.le hr hr1
    (by simpa only [mul_div_assoc] using hbudget p q hp hq)
  simpa only [mul_div_assoc] using hh

/-- The all-positive-solutions quantitative part of the original
least-energy proposition, proved without assuming an attained minimizer. -/
theorem all_positive_energy_quantitative (D : Domain)
    (hg : ∀x∈frontier D.region, C4GraphBoundaryAt D.region x) :
    ∃C : ℝ, 0 < C ∧ ∀p q : ℝ, ∀_hp : 2 ≤ p, ∀_hq : 2 ≤ q,
      ∀u : Solution D p q,
      8*Real.pi*Real.exp 1-C*Real.log (min p q)/(min p q) ≤
        (2*p*q/(p+q))*solutionEnergy u := by
  obtain ⟨C,hC,hbudget⟩ := actual_quotient_energy_value_budget D hg
  refine ⟨C,hC,?_⟩
  intro p q hp hq u
  have he := mul_le_mul_of_nonneg_left (positive_solution_energy_lower D hg hp hq u)
    (harmonic_exponent_normalization hp hq).1.le
  have hb := (abs_le.mp (hbudget p q hp hq)).1
  change (2*p*q/(p+q))*quotientEnergy D hg p q hp hq ≤ _ at he
  linarith

end PlanarPDE.LeastEnergy
