import FiniteExpansionCentralPotentialChart
import FiniteExpansionCentralSourceContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

theorem Solution.ratioCentral_potential_equations {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      (sol.ratioCentralDerivative hs κ t).1+
        (sol.complexPotentialDataV hs).banachPotential
          (fun r => Complex.ofReal (sol.ratioCentralSourceV hs κ t r))=
            (sol.complexPotentialDataU hs).reciprocalWeight ∧
      (sol.ratioCentralDerivative hs κ t).2+
        (sol.complexPotentialDataU hs).banachPotential
          (fun r => Complex.ofReal (sol.ratioCentralSourceU hs κ t r))=0 := by
  let dU := sol.complexPotentialDataU hs
  let dV := sol.complexPotentialDataV hs
  let ΓU := sol.ratioCentralPotentialChartU hs κ
  let ΓV := sol.ratioCentralPotentialChartV hs κ
  have hΓ := sol.ratioCentralPotentialCharts_contDiffAt hs κ 1
  have hΓ0 := sol.ratioCentralPotentialCharts_zero hs κ
  have hpot := sol.actual_squaredPotentials_contDiffAt hs 1
  have hPV : ContDiffAt ℝ 1 (fun z => dV.squaredPotential (ΓV z)) 0 := by
    have hh : ContDiffAt ℝ 1 dV.squaredPotential (ΓV 0) := by
      dsimp only [ΓV]
      rw [hΓ0.1]
      exact hpot.2
    exact hh.comp 0 hΓ.1
  have hPU : ContDiffAt ℝ 1 (fun z => dU.squaredPotential (ΓU z)) 0 := by
    have hh : ContDiffAt ℝ 1 dU.squaredPotential (ΓU 0) := by
      dsimp only [ΓU]
      rw [hΓ0.2]
      exact hpot.1
    exact hh.comp 0 hΓ.2
  obtain ⟨K,η₀,C₀,hK,hη₀,hU,hV,hupperU,hupperV⟩ := sol.actual_squaredPotential_jet_envelope_data hs
  have hDV := dV.centralPotential_deriv_eventually hK hV hη₀ hupperV hΓ.1 hΓ0.1
  have hDU := dU.centralPotential_deriv_eventually hK hU hη₀ hupperU hΓ.2 hΓ0.2
  let ψ : ℝ×ℝ → SquaredBranchParameter := fun z => ((z.1,z.1/Real.sqrt κ),z.2)
  have hψ : ContinuousAt ψ 0 :=
    (continuousAt_fst.prodMk (continuousAt_fst.div_const _)).prodMk continuousAt_snd
  have hψ0 : ψ 0=0 := by ext <;> simp [ψ]
  have hψt : Tendsto ψ (𝓝 0) (𝓝 0) := by simpa only [hψ0] using hψ.tendsto
  have hEq := hψt.eventually (sol.squaredBranch_equation hs)
  have ht : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [ht.eventually ((sol.ratioSquaredBranch_contDiffAt hs 1 κ).eventually (by simp)),
    ht.eventually (hPV.eventually (by simp)),ht.eventually (hPU.eventually (by simp)),
    ht.eventually hDV,ht.eventually hDU,
    ht.eventually (eventually_eventually_nhds.mpr hEq)] with t hyt hpV hpU hdV hdU he
  have hline : Tendsto (fun τ : ℝ => (t,τ)) (𝓝 0) (𝓝 (t,0)) :=
    continuousAt_const.prodMk continuousAt_id
  have hy : DifferentiableAt ℝ (fun τ => sol.ratioSquaredBranch hs κ (t,τ)) 0 :=
    (hyt.comp (f := fun τ : ℝ => (t,τ)) 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have hpv : DifferentiableAt ℝ (fun τ => dV.squaredPotential (ΓV (t,τ))) 0 :=
    (hpV.comp (f := fun τ : ℝ => (t,τ)) 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have hpu : DifferentiableAt ℝ (fun τ => dU.squaredPotential (ΓU (t,τ))) 0 :=
    (hpU.comp (f := fun τ : ℝ => (t,τ)) 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have heV : (fun τ => (sol.ratioSquaredBranch hs κ (t,τ)).1+
      dV.squaredPotential (ΓV (t,τ))-dV.squaredPotential 0-τ • dU.reciprocalWeight)
      =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [hline.eventually he] with τ hτ
    exact congrArg Prod.fst hτ
  have heU : (fun τ => (sol.ratioSquaredBranch hs κ (t,τ)).2+
      dU.squaredPotential (ΓU (t,τ))-dU.squaredPotential 0-τ • (0:LogProfileSpace))
      =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [hline.eventually he] with τ hτ
    have hh : (sol.ratioSquaredBranch hs κ (t,τ)).2+
        dU.squaredPotential (ΓU (t,τ))-dU.squaredPotential 0=0 := congrArg Prod.snd hτ
    simpa only [smul_zero,sub_zero] using hh
  have hVeq := RadialPower.deriv_of_local_affine_equation hy.fst hpv heV
  have hUeq := RadialPower.deriv_of_local_affine_equation hy.snd hpu heU
  have hfst := ((ContinuousLinearMap.fst ℝ LogProfileSpace LogProfileSpace).hasFDerivAt.comp_hasDerivAt
    0 hy.hasDerivAt).deriv
  have hsnd := ((ContinuousLinearMap.snd ℝ LogProfileSpace LogProfileSpace).hasFDerivAt.comp_hasDerivAt
    0 hy.hasDerivAt).deriv
  change deriv (fun x => (sol.ratioSquaredBranch hs κ (t,x)).1) 0=
    (sol.ratioCentralDerivative hs κ t).1 at hfst
  change deriv (fun x => (sol.ratioSquaredBranch hs κ (t,x)).2) 0=
    (sol.ratioCentralDerivative hs κ t).2 at hsnd
  dsimp only [ΓV,ΓU] at hVeq hUeq
  rw [hfst,hdV] at hVeq
  rw [hsnd,hdU] at hUeq
  exact ⟨hVeq,hUeq⟩

end RadialShooting

#print axioms RadialShooting.Solution.ratioCentral_potential_equations
