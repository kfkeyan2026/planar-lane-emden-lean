import FiniteExpansionJointPotentialEquations
import SourceValueRatioUniform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

theorem Solution.centeredRatio_value_potential_equations {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ z : (ℝ×ℝ)×ℝ in 𝓝 0,
      (sol.centeredRatioBranch hs κ z).1+
        (sol.complexPotentialDataV hs).squaredPotential (sol.ratioCentralJointChartV hs κ z)=
          (sol.complexPotentialDataV hs).squaredPotential 0+
            z.2 • (sol.complexPotentialDataU hs).reciprocalWeight ∧
      (sol.centeredRatioBranch hs κ z).2+
        (sol.complexPotentialDataU hs).squaredPotential (sol.ratioCentralJointChartU hs κ z)=
          (sol.complexPotentialDataU hs).squaredPotential 0 := by
  let ψ := fun z : (ℝ×ℝ)×ℝ => squaredRatioCoordinate (ratioParameterOffset κ z)
  have hbase : ratioParameterOffset κ 0=((0,κ),0) := by ext <;> simp [ratioParameterOffset]
  have hψ : ContinuousAt ψ 0 := by
    have hh := (squaredRatioCoordinate_contDiffAt 0 hκ).continuousAt
    rw [←hbase] at hh
    exact hh.comp (ratioParameterOffset_contDiff κ 0).continuous.continuousAt
  have hψ0 : ψ 0=0 := by simp only [ψ,hbase,squaredRatioCoordinate_base]
  have hψt : Tendsto ψ (𝓝 0) (𝓝 0) := by simpa only [hψ0] using hψ.tendsto
  filter_upwards [hψt.eventually (sol.squaredBranch_equation hs)] with z hz
  constructor
  · have hV : (sol.centeredRatioBranch hs κ z).1+
        (sol.complexPotentialDataV hs).squaredPotential (sol.ratioCentralJointChartV hs κ z)-
          (sol.complexPotentialDataV hs).squaredPotential 0-
            z.2 • (sol.complexPotentialDataU hs).reciprocalWeight=0 := congrArg Prod.fst hz
    simpa only [add_comm] using sub_eq_iff_eq_add.mp (sub_eq_zero.mp hV)
  · have hU : (sol.centeredRatioBranch hs κ z).2+
        (sol.complexPotentialDataU hs).squaredPotential (sol.ratioCentralJointChartU hs κ z)-
          (sol.complexPotentialDataU hs).squaredPotential 0=0 := congrArg Prod.snd hz
    exact sub_eq_zero.mp hU

theorem Solution.centeredRatioValueSources_continuous_eventually {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    ∀ᶠ z : (ℝ×ℝ)×ℝ in 𝓝 0,
      ContinuousOn ((sol.complexPotentialDataV hs).squaredSource
        (sol.ratioCentralPotentialChartV hs (κ+z.1.2) (z.1.1,z.2))) (Ici 0) ∧
      ContinuousOn ((sol.complexPotentialDataU hs).squaredSource
        (sol.ratioCentralPotentialChartU hs (κ+z.1.2) (z.1.1,z.2))) (Ici 0) :=
  Eventually.of_forall (fun _ => ⟨ComplexPotentialData.squaredSource_continuousOn _ _,
    ComplexPotentialData.squaredSource_continuousOn _ _⟩)

end RadialShooting

#print axioms RadialShooting.Solution.centeredRatio_value_potential_equations
#print axioms RadialShooting.Solution.centeredRatioValueSources_continuous_eventually
