import SourceValueParameterUniform
import SourceCentralRatioUniform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section
namespace RadialShooting

/-- A single positive radius and constant control both actual source-value
remainders for every nearby positive ratio and central shift. -/
theorem Solution.ratioSourceValues_parameter_uniform_L1_remainder {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ b < κ₀ ∧
      ∀ κ : ℝ, |κ-κ₀| ≤ b → ∀ τ : ℝ, |τ| ≤ b → ∀ ρ ∈ Icc 0 (b^2),
        (sol.complexPotentialDataV hs).ValueL1QuadraticBound
          (sol.ratioCentralPotentialChartV hs κ) C τ ρ ∧
        (sol.complexPotentialDataU hs).ValueL1QuadraticBound
          (sol.ratioCentralPotentialChartU hs κ) C τ ρ := by
  obtain ⟨K,η₀,C₀,hK,hη₀,hU,hV,hupperU,hupperV⟩ := sol.actual_squaredPotential_jet_envelope_data hs
  obtain ⟨bV,CV,hbV,hCV,hVb⟩ := (sol.complexPotentialDataV hs).sourceValue_parameter_uniform_L1_remainder
    hK hV hη₀ hupperV (sol.ratioCentralJointCharts_contDiffAt hs hκ₀ 5).1
    (sol.ratioCentralJointCharts_zero hs κ₀).1 (sol.ratioCentralJointCharts_source_even hs hκ₀).1
  obtain ⟨bU,CU,hbU,hCU,hUb⟩ := (sol.complexPotentialDataU hs).sourceValue_parameter_uniform_L1_remainder
    hK hU hη₀ hupperU (sol.ratioCentralJointCharts_contDiffAt hs hκ₀ 5).2
    (sol.ratioCentralJointCharts_zero hs κ₀).2 (sol.ratioCentralJointCharts_source_even hs hκ₀).2
  let b := min (min bV bU) (κ₀/2)
  have hb : 0 < b := lt_min (lt_min hbV hbU) (half_pos hκ₀)
  have hbV' : b ≤ bV := (min_le_left _ _).trans (min_le_left _ _)
  have hbU' : b ≤ bU := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨b,CV+CU,hb,add_pos hCV hCU,(min_le_right _ _).trans_lt (by linarith),?_⟩
  intro κ hκ τ hτ ρ hρ
  have hv := hVb (κ-κ₀) (by simpa only [Real.norm_eq_abs] using hκ.trans hbV')
    τ (hτ.trans hbV') ρ ⟨hρ.1,hρ.2.trans (pow_le_pow_left₀ hb.le hbV' 2)⟩
  have hu := hUb (κ-κ₀) (by simpa only [Real.norm_eq_abs] using hκ.trans hbU')
    τ (hτ.trans hbU') ρ ⟨hρ.1,hρ.2.trans (pow_le_pow_left₀ hb.le hbU' 2)⟩
  have heV : RadialPower.middleParameterSlice (sol.ratioCentralJointChartV hs κ₀) (κ-κ₀)=
      sol.ratioCentralPotentialChartV hs κ := by
    funext z
    simp [RadialPower.middleParameterSlice,Solution.ratioCentralJointChartV]
  have heU : RadialPower.middleParameterSlice (sol.ratioCentralJointChartU hs κ₀) (κ-κ₀)=
      sol.ratioCentralPotentialChartU hs κ := by
    funext z
    simp [RadialPower.middleParameterSlice,Solution.ratioCentralJointChartU]
  rw [heV] at hv
  rw [heU] at hu
  exact ⟨hv.mono (by linarith),hu.mono (by linarith)⟩


end RadialShooting

#print axioms RadialShooting.Solution.ratioSourceValues_parameter_uniform_L1_remainder
