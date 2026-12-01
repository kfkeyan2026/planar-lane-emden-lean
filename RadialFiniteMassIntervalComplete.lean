import RadialShootingComplete
import RadialEntireEndpointMasses

set_option autoImplicit false
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ENNReal
noncomputable section

namespace RadialShooting

/-- The original definition of J uses a sum of extended nonnegative masses.
This agrees with the proved integrability-based finite-mass set. -/
theorem finite_mass_parameters_eq_extended (family : ∀ s, Solution s) :
    finiteMassParameters family =
      {s | extendedRadialMass (family s).v + extendedRadialMass (family s).u < ∞} := by
  ext s
  change FiniteMass (family s) ↔ _
  rw [finite_mass_iff_extended]
  change (_ ∧ _) ↔ extendedRadialMass (family s).v + extendedRadialMass (family s).u < ∞
  rw [ENNReal.add_lt_top]
  simp only [lt_top_iff_ne_top]
  exact and_comm

/-- Unconditional full manuscript Proposition 2.4. The solution family is
constructed, J is defined by genuine possibly infinite masses, the interior
mass identity uses actual integrals, and endpoint infinity is literal. -/
theorem manuscript_finite_mass_interval :
    ∃ S : ℝ, 0 < S ∧
      {s | extendedRadialMass (globalSolution s).v +
        extendedRadialMass (globalSolution s).u < ∞} = Ioo (-S) S ∧
      (∀ s ∈ Ioo (-S) S,
        2 < (∫ r in Ioi 0,r*Real.exp ((globalSolution s).v r)) ∧
        2 < (∫ r in Ioi 0,r*Real.exp ((globalSolution s).u r)) ∧
        (∫ r in Ioi 0,r*Real.exp ((globalSolution s).v r))*
          (∫ r in Ioi 0,r*Real.exp ((globalSolution s).u r)) =
          2*((∫ r in Ioi 0,r*Real.exp ((globalSolution s).v r))+
            (∫ r in Ioi 0,r*Real.exp ((globalSolution s).u r)))) ∧
      extendedRadialMass (globalSolution S).v = 2 ∧
      extendedRadialMass (globalSolution S).u = ∞ ∧
      extendedRadialMass (globalSolution (-S)).v = ∞ ∧
      extendedRadialMass (globalSolution (-S)).u = 2 ∧
      (∀ s ∈ ({-S,S} : Set ℝ),
        (∀ r > 0,
          deriv (deriv (globalSolution s).u) r + deriv (globalSolution s).u r/r +
            Real.exp ((globalSolution s).v r) = 0 ∧
          deriv (deriv (globalSolution s).v) r + deriv (globalSolution s).v r/r +
            Real.exp ((globalSolution s).u r) = 0) ∧
        (globalSolution s).u 0 = s ∧ (globalSolution s).v 0 = 0 ∧
        deriv (globalSolution s).u 0 = 0 ∧ deriv (globalSolution s).v 0 = 0) := by
  let S := shootingEndpoint globalSolution
  have hJ := finite_mass_parameters_interval globalSolution
  have he := shooting_endpoint_masses globalSolution
  refine ⟨S,hJ.1,?_,?_,he.1,he.2.1,he.2.2.1,he.2.2.2,?_⟩
  · rw [←finite_mass_parameters_eq_extended]
    exact hJ.2
  · intro s hs
    have hm : FiniteMass (globalSolution s) := by
      change s ∈ finiteMassParameters globalSolution
      rw [hJ.2]
      exact hs
    exact (globalSolution s).finite_mass_identity hm.1 hm.2
  · intro s _
    exact global_classical_ivp s

end RadialShooting

#print axioms RadialShooting.finite_mass_parameters_eq_extended
#print axioms RadialShooting.manuscript_finite_mass_interval
