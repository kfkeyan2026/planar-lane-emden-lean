import RadialOpenIntervalShape
import RadialEntireMassSymmetry

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

namespace RadialShooting

def shootingEndpoint (family : ∀ s, Solution s) : ℝ := sSup (finiteMassParameters family)

theorem finite_mass_parameters_interval (family : ∀ s, Solution s) :
    0 < shootingEndpoint family ∧
    finiteMassParameters family = Ioo (-shootingEndpoint family) (shootingEndpoint family) :=
  open_symmetric_interval_shape (zero_mem_finite_mass_parameters family)
    (finite_mass_parameters_isOpen family) (finite_mass_parameters_ordConnected family)
    (finite_mass_parameters_bddAbove family) (finite_mass_parameters_symmetric family)

theorem shooting_endpoints_not_finite (family : ∀ s, Solution s) :
    ¬ FiniteMass (family (shootingEndpoint family)) ∧
    ¬ FiniteMass (family (-shootingEndpoint family)) := by
  have he := (finite_mass_parameters_interval family).2
  constructor
  · intro h
    have hh : shootingEndpoint family ∈ finiteMassParameters family := h
    rw [he] at hh
    exact lt_irrefl _ hh.2
  · intro h
    have hh : -shootingEndpoint family ∈ finiteMassParameters family := h
    rw [he] at hh
    exact lt_irrefl _ hh.1

end RadialShooting

#print axioms RadialShooting.finite_mass_parameters_interval
#print axioms RadialShooting.shooting_endpoints_not_finite
