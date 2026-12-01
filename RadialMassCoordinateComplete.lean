import RadialMassInverseSmooth
import RadialPrescribedMassUniqueness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

/-- Full manuscript Proposition 2.6, without a supplied solution family
or a smoothness assumption. The actual globally constructed shooting
solutions define the masses and their finite-mass interval. The statement
includes every-order smoothness, both differentiated mass integrals and
strict signs, the smooth ratio bijection and its nonvanishing derivative,
the smooth inverse, exact masses, normalized uniqueness, and uniqueness
up to one common dilation for unrestricted regular radial solutions. -/
theorem manuscript_mass_coordinate :
    let J := finiteMassParameters globalSolution
    let S := shootingEndpoint globalSolution
    (0<S ∧ J=Ioo (-S) S) ∧
    ContDiffOn ℝ ∞ (shootingMassA globalSolution) J ∧
    ContDiffOn ℝ ∞ (shootingMassB globalSolution) J ∧
    (∀ s ∈ J,
      deriv (shootingMassA globalSolution) s =
        -(∫ r in Ioi 0,r*Real.exp ((globalSolution s).v r)*
          (actualLinearizedSolution globalSolution s).Q r) ∧
      deriv (shootingMassB globalSolution) s =
        (∫ r in Ioi 0,r*Real.exp ((globalSolution s).u r)*
          (actualLinearizedSolution globalSolution s).P r) ∧
      deriv (shootingMassA globalSolution) s<0 ∧
      0<deriv (shootingMassB globalSolution) s) ∧
    ContDiffOn ℝ ∞ (shootingMassRatio globalSolution) J ∧
    StrictAntiOn (shootingMassRatio globalSolution) J ∧
    BijOn (shootingMassRatio globalSolution) J (Ioi 0) ∧
    (∀ s ∈ J,
      deriv (shootingMassRatio globalSolution) s =
        (deriv (shootingMassA globalSolution) s*shootingMassB globalSolution s-
          shootingMassA globalSolution s*deriv (shootingMassB globalSolution) s)/
          (shootingMassB globalSolution s)^2 ∧
      deriv (shootingMassRatio globalSolution) s<0) ∧
    ContDiffOn ℝ ∞ (massRatioParameter globalSolution) (Ioi 0) ∧
    (∀ k>0,
      massRatioParameter globalSolution k ∈ J ∧
      FiniteMass (globalSolution (massRatioParameter globalSolution k)) ∧
      (globalSolution (massRatioParameter globalSolution k)).v 0=0 ∧
      shootingMassRatio globalSolution (massRatioParameter globalSolution k)=k ∧
      shootingMassA globalSolution (massRatioParameter globalSolution k)=2*(1+k) ∧
      shootingMassB globalSolution (massRatioParameter globalSolution k)=2*(1+1/k) ∧
      HasDerivAt (massRatioParameter globalSolution)
        (deriv (shootingMassRatio globalSolution) (massRatioParameter globalSolution k))⁻¹ k ∧
      (∀ sol : EntireRadialSolution, sol.HasFiniteMass → sol.v 0=0 → sol.massA/sol.massB=k →
        ∀ r≥0,
          sol.u r=(globalSolution (massRatioParameter globalSolution k)).u r ∧
          sol.v r=(globalSolution (massRatioParameter globalSolution k)).v r)) ∧
    (∀ sol₁ sol₂ : EntireRadialSolution,
      sol₁.HasFiniteMass → sol₂.HasFiniteMass →
      sol₁.massA=sol₂.massA → sol₁.massB=sol₂.massB →
      ∃ t : ℝ, 0<t ∧ ∀ r≥0,
        sol₂.u r=sol₁.u (t*r)+2*Real.log t ∧
        sol₂.v r=sol₁.v (t*r)+2*Real.log t) := by
  dsimp only
  refine ⟨finite_mass_parameters_interval globalSolution,
    (shooting_masses_contDiffOn globalSolution).1,
    (shooting_masses_contDiffOn globalSolution).2,
    (fun _ hs => shooting_mass_derivatives globalSolution hs),
    shooting_ratio_contDiffOn globalSolution,
    shooting_ratio_strictAnti globalSolution,
    shooting_ratio_bijOn globalSolution,?_,
    massRatioParameter_contDiffOn globalSolution,?_,?_⟩
  · intro s hs
    exact ⟨(shooting_ratio_derivative globalSolution hs).1.deriv,
      (shooting_ratio_derivative globalSolution hs).2⟩
  · intro k hk
    have hs := massRatioParameter_spec globalSolution hk
    have hm := massRatioParameter_masses globalSolution hk
    refine ⟨hs.1,hs.1,(globalSolution (massRatioParameter globalSolution k)).initial_v,
      hs.2,hm.1,hm.2,massRatioParameter_hasDerivAt globalSolution hk,?_⟩
    intro sol hf h0 hratio
    exact (sol.normalized_ratio_unique hf h0 hratio).2
  · intro sol₁ sol₂ hf₁ hf₂ hA hB
    exact sol₁.prescribed_mass_unique_dilation sol₂ hf₁ hf₂ hA hB

end RadialShooting

#print axioms RadialShooting.manuscript_mass_coordinate
