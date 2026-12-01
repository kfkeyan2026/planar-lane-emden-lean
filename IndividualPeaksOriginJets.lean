import NonlinearProfilePlanarJets

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace RadialPower.IndividualPeaks

open RadialShooting NonlinearFixedPoint

noncomputable section

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem finite_profile_origin_jets {p q s : ℝ} (a : PowerSolution p q s)
    (hp : 1 < p) (hq : 1 < q) :
    fderiv ℝ (fun y : Plane => a.u ‖y‖) 0 = 0 ∧
    fderiv ℝ (fun y : Plane => a.v ‖y‖) 0 = 0 ∧
    fderiv ℝ (fderiv ℝ (fun y : Plane => a.u ‖y‖)) 0 =
      (-(1 : ℝ) / 2) • ((innerSL ℝ (E := Plane)).restrictScalars ℝ) ∧
    fderiv ℝ (fderiv ℝ (fun y : Plane => a.v ‖y‖)) 0 =
      (-powerSource q s / 2) •
        ((innerSL ℝ (E := Plane)).restrictScalars ℝ) := by
  obtain ⟨⟨Mu, hMu⟩, ⟨Mv, hMv⟩⟩ :=
    finitePower_source_quadratic a hp hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [norm_zero, map_zero, smul_zero] using
      (a.equation_u.radial_hasFDerivAt_massAverage
        a.initial_du (0 : Plane)).fderiv
  · simpa only [norm_zero, map_zero, smul_zero] using
      (a.equation_v.radial_hasFDerivAt_massAverage
        a.initial_dv (0 : Plane)).fderiv
  · rw [a.equation_u.radial_hessian a.initial_du hMu (0 : Plane)]
    simp [RadialShooting.radialDerivative, massAverage_zero,
      a.initial_v, powerSource_at_zero]
  · rw [a.equation_v.radial_hessian a.initial_dv hMv (0 : Plane)]
    simp [RadialShooting.radialDerivative, massAverage_zero, a.initial_u]

end

end RadialPower.IndividualPeaks
