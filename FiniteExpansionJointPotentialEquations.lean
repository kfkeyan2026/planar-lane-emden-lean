import FiniteExpansionJointPotentialDerivative
import FiniteExpansionJointRatioTaylor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

theorem Solution.centeredRatio_central_potential_equations {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ z : (ℝ×ℝ)×ℝ in 𝓝 0,
      (RadialPower.lastParameterPartial (sol.centeredRatioBranch hs κ) z).1+
        (sol.complexPotentialDataV hs).banachPotential (fun r => Complex.ofReal
          ((sol.complexPotentialDataV hs).centralSource
            (sol.ratioCentralPotentialChartV hs (κ+z.1.2)) (z.1.1,z.2) r))=
              (sol.complexPotentialDataU hs).reciprocalWeight ∧
      (RadialPower.lastParameterPartial (sol.centeredRatioBranch hs κ) z).2+
        (sol.complexPotentialDataU hs).banachPotential (fun r => Complex.ofReal
          ((sol.complexPotentialDataU hs).centralSource
            (sol.ratioCentralPotentialChartU hs (κ+z.1.2)) (z.1.1,z.2) r))=0 := by
  let dU := sol.complexPotentialDataU hs
  let dV := sol.complexPotentialDataV hs
  let ΓU := sol.ratioCentralJointChartU hs κ
  let ΓV := sol.ratioCentralJointChartV hs κ
  let F := sol.centeredRatioBranch hs κ
  have hΓ := sol.ratioCentralJointCharts_contDiffAt hs hκ 1
  have hΓ0 := sol.ratioCentralJointCharts_zero hs κ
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
  have hDV := dV.centralPotential_joint_deriv_eventually hK hV hη₀ hupperV hΓ.1 hΓ0.1
  have hDU := dU.centralPotential_joint_deriv_eventually hK hU hη₀ hupperU hΓ.2 hΓ0.2
  let ψ := fun z : (ℝ×ℝ)×ℝ => squaredRatioCoordinate (ratioParameterOffset κ z)
  have hbase : ratioParameterOffset κ 0=((0,κ),0) := by ext <;> simp [ratioParameterOffset]
  have hψ : ContinuousAt ψ 0 := by
    have hh := (squaredRatioCoordinate_contDiffAt 0 hκ).continuousAt
    rw [←hbase] at hh
    exact hh.comp (ratioParameterOffset_contDiff κ 0).continuous.continuousAt
  have hψ0 : ψ 0=0 := by simp only [ψ,hbase,squaredRatioCoordinate_base]
  have hψt : Tendsto ψ (𝓝 0) (𝓝 0) := by simpa only [hψ0] using hψ.tendsto
  have hEq := hψt.eventually (sol.squaredBranch_equation hs)
  filter_upwards [(sol.centeredRatioBranch_contDiffAt hs hκ 1).eventually (by simp),
    hPV.eventually (by simp),hPU.eventually (by simp),hDV,hDU,
    eventually_eventually_nhds.mpr hEq] with z hyt hpV hpU hdV hdU he
  have hline : Tendsto (fun τ : ℝ => (z.1,τ)) (𝓝 z.2) (𝓝 z) :=
    continuousAt_const.prodMk continuousAt_id
  have hy : DifferentiableAt ℝ (fun τ => F (z.1,τ)) z.2 :=
    (hyt.comp (f := fun τ : ℝ => (z.1,τ)) z.2
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have hpv : DifferentiableAt ℝ (fun τ => dV.squaredPotential (ΓV (z.1,τ))) z.2 :=
    (hpV.comp (f := fun τ : ℝ => (z.1,τ)) z.2
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have hpu : DifferentiableAt ℝ (fun τ => dU.squaredPotential (ΓU (z.1,τ))) z.2 :=
    (hpU.comp (f := fun τ : ℝ => (z.1,τ)) z.2
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have heV : (fun τ => (F (z.1,τ)).1+dV.squaredPotential (ΓV (z.1,τ))-
      dV.squaredPotential 0-τ • dU.reciprocalWeight) =ᶠ[𝓝 z.2] (fun _ => 0) := by
    filter_upwards [hline.eventually he] with τ hτ
    exact congrArg Prod.fst hτ
  have heU : (fun τ => (F (z.1,τ)).2+dU.squaredPotential (ΓU (z.1,τ))-
      dU.squaredPotential 0-τ • (0:LogProfileSpace)) =ᶠ[𝓝 z.2] (fun _ => 0) := by
    filter_upwards [hline.eventually he] with τ hτ
    have hh : (F (z.1,τ)).2+dU.squaredPotential (ΓU (z.1,τ))-dU.squaredPotential 0=0 :=
      congrArg Prod.snd hτ
    simpa only [smul_zero,sub_zero] using hh
  have hVeq := RadialPower.deriv_of_local_affine_equation_at hy.fst hpv heV
  have hUeq := RadialPower.deriv_of_local_affine_equation_at hy.snd hpu heU
  have hfst := ((ContinuousLinearMap.fst ℝ LogProfileSpace LogProfileSpace).hasFDerivAt.comp_hasDerivAt
    z.2 hy.hasDerivAt).deriv
  have hsnd := ((ContinuousLinearMap.snd ℝ LogProfileSpace LogProfileSpace).hasFDerivAt.comp_hasDerivAt
    z.2 hy.hasDerivAt).deriv
  change deriv (fun x => (F (z.1,x)).1) z.2=(RadialPower.lastParameterPartial F z).1 at hfst
  change deriv (fun x => (F (z.1,x)).2) z.2=(RadialPower.lastParameterPartial F z).2 at hsnd
  rw [hfst,hdV] at hVeq
  rw [hsnd,hdU] at hUeq
  exact ⟨hVeq,hUeq⟩

theorem Solution.centeredRatioCentralSources_continuous_eventually {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ z : (ℝ×ℝ)×ℝ in 𝓝 0,
      ContinuousOn ((sol.complexPotentialDataV hs).centralSource
        (sol.ratioCentralPotentialChartV hs (κ+z.1.2)) (z.1.1,z.2)) (Ici 0) ∧
      ContinuousOn ((sol.complexPotentialDataU hs).centralSource
        (sol.ratioCentralPotentialChartU hs (κ+z.1.2)) (z.1.1,z.2)) (Ici 0) := by
  have hΓ := sol.ratioCentralJointCharts_contDiffAt hs hκ 1
  have hΓ0 := sol.ratioCentralJointCharts_zero hs κ
  filter_upwards [(sol.complexPotentialDataV hs).centralSource_joint_continuousOn_eventually hΓ.1 hΓ0.1,
    (sol.complexPotentialDataU hs).centralSource_joint_continuousOn_eventually hΓ.2 hΓ0.2]
    with z hV hU
  exact ⟨hV,hU⟩

end RadialShooting

#print axioms RadialShooting.Solution.centeredRatio_central_potential_equations
#print axioms RadialShooting.Solution.centeredRatioCentralSources_continuous_eventually
