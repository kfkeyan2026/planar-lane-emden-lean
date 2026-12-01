import FiniteExpansionCentralPotentialCoefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

theorem Solution.ratioCentralCoefficient_potential_equations {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    (sol.ratioCentralCoefficient hs κ).1+
      (sol.complexPotentialDataV hs).banachPotential
        (fun r => Complex.ofReal (sol.ratioCentralSourceCoefficientV hs κ r))=0 ∧
    (sol.ratioCentralCoefficient hs κ).2+
      (sol.complexPotentialDataU hs).banachPotential
        (fun r => Complex.ofReal (sol.ratioCentralSourceCoefficientU hs κ r))=0 := by
  have hy := sol.ratioCentral_hasDerivWithinAt hs κ
  have hp := sol.ratioCentralPotentials_hasDerivWithinAt hs hκ
  have hroot : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.tendsto 0
  have he := hroot.eventually (sol.ratioCentral_potential_equations hs κ)
  have hfst := (ContinuousLinearMap.fst ℝ LogProfileSpace LogProfileSpace).hasFDerivAt.comp_hasDerivWithinAt 0 hy
  have hsnd := (ContinuousLinearMap.snd ℝ LogProfileSpace LogProfileSpace).hasFDerivAt.comp_hasDerivWithinAt 0 hy
  have hV := hfst.add hp.1
  have hU := hsnd.add hp.2
  have heV : (fun _ : ℝ => (sol.complexPotentialDataU hs).reciprocalWeight) =ᶠ[𝓝[Ici 0] 0]
      (fun ρ => (sol.ratioCentralDerivative hs κ (Real.sqrt ρ)).1+
        (sol.complexPotentialDataV hs).banachPotential
          (fun r => Complex.ofReal (sol.ratioCentralSourceV hs κ (Real.sqrt ρ) r))) :=
    (he.mono (fun _ h => h.1.symm)).filter_mono nhdsWithin_le_nhds
  have heU : (fun _ : ℝ => (0:LogProfileSpace)) =ᶠ[𝓝[Ici 0] 0]
      (fun ρ => (sol.ratioCentralDerivative hs κ (Real.sqrt ρ)).2+
        (sol.complexPotentialDataU hs).banachPotential
          (fun r => Complex.ofReal (sol.ratioCentralSourceU hs κ (Real.sqrt ρ) r))) :=
    (he.mono (fun _ h => h.2.symm)).filter_mono nhdsWithin_le_nhds
  have hVc := hV.congr_of_eventuallyEq_of_mem heV (by simp : (0:ℝ)∈Ici 0)
  have hUc := hU.congr_of_eventuallyEq_of_mem heU (by simp : (0:ℝ)∈Ici 0)
  exact ⟨(uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ hVc
      (hasDerivWithinAt_const (0:ℝ) (Ici 0) ((sol.complexPotentialDataU hs).reciprocalWeight)),
    (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ hUc
      (hasDerivWithinAt_const (0:ℝ) (Ici 0) (0:LogProfileSpace))⟩

end RadialShooting

#print axioms RadialShooting.Solution.ratioCentralCoefficient_potential_equations
