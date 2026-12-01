import FiniteExpansionCentralCoefficientEquation
import FiniteExpansionPotentialNormRemainder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

/-- A true radial logarithmic norm estimate for the actual central derivative.
The radial derivative part follows from the actual potential equations. -/
theorem Solution.ratioCentral_full_log_quadratic_remainder {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ ρ ∈ Icc 0 δ,
      radialLogNorm (weightedProfileReal (sol.complexPotentialDataU hs)
        ((sol.ratioCentralDerivative hs κ (Real.sqrt ρ)).1-
          (sol.ratioCentralDerivative hs κ 0).1-ρ • (sol.ratioCentralCoefficient hs κ).1))+
      radialLogNorm (weightedProfileReal (sol.complexPotentialDataV hs)
        ((sol.ratioCentralDerivative hs κ (Real.sqrt ρ)).2-
          (sol.ratioCentralDerivative hs κ 0).2-ρ • (sol.ratioCentralCoefficient hs κ).2)) ≤ C*ρ^2 := by
  obtain ⟨δ,C,hδ,hC,hb⟩ := sol.ratioCentralSources_L1_remainder hs κ
  have hroot : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.tendsto 0
  have hcont := sol.ratioCentralSources_continuous_eventually hs κ
  have heq := sol.ratioCentral_potential_equations hs κ
  have hc0 := hcont.self_of_nhds
  have he0 := heq.self_of_nhds
  have hgood := hroot.eventually (hcont.and heq)
  obtain ⟨ε,hε,hεgood⟩ := Metric.mem_nhds_iff.mp hgood
  have hcoef := sol.ratioCentralCoefficient_potential_equations hs hκ
  have hcz := sol.ratioCentralSourceCoefficients_continuousOn hs hκ
  have hbase := hb 0 ⟨le_rfl,hδ.le⟩
  simp only [Real.sqrt_zero] at hbase
  have hi0V : IntegrableOn (fun r => radialSourceWeight r*|sol.ratioCentralSourceV hs κ 0 r|) (Ioi 0) := by
    exact (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr hbase.1
  have hi0U : IntegrableOn (fun r => radialSourceWeight r*|sol.ratioCentralSourceU hs κ 0 r|) (Ioi 0) := by
    exact (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr hbase.2.1
  refine ⟨min δ (ε/2),2*C,lt_min hδ (by positivity),by positivity,?_⟩
  intro ρ hρ
  have hh := hb ρ ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩
  have hg := hεgood (show ρ ∈ Metric.ball (0:ℝ) ε by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hρ.1]
    exact lt_of_le_of_lt (hρ.2.trans (min_le_right _ _)) (by linarith))
  obtain ⟨hiV,hiU,hiZV,hiZU,hiEV,hiEU,hbound⟩ := hh
  have toSet (f : ℝ → ℝ)
      (hi : Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r*|f r|) positiveRadiusMeasure) :
      IntegrableOn (fun r => radialSourceWeight r*|f r|) (Ioi 0) :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr hi
  have hiV' := toSet (sol.ratioCentralSourceV hs κ (Real.sqrt ρ)) hiV
  have hiU' := toSet (sol.ratioCentralSourceU hs κ (Real.sqrt ρ)) hiU
  have hiZV' := toSet (sol.ratioCentralSourceCoefficientV hs κ) hiZV
  have hiZU' := toSet (sol.ratioCentralSourceCoefficientU hs κ) hiZU
  have hiEV' := toSet (fun r => sol.ratioCentralSourceV hs κ (Real.sqrt ρ) r-
    sol.ratioCentralSourceV hs κ 0 r-ρ*sol.ratioCentralSourceCoefficientV hs κ r) hiEV
  have hiEU' := toSet (fun r => sol.ratioCentralSourceU hs κ (Real.sqrt ρ) r-
    sol.ratioCentralSourceU hs κ 0 r-ρ*sol.ratioCentralSourceCoefficientU hs κ r) hiEU
  have hV := (sol.complexPotentialDataV hs).full_log_remainder_of_potential_equations
    hg.1.1 hc0.1 hcz.1 hiV' hi0V hiZV' hg.2.1 he0.1 hcoef.1 ρ hiEV'
  have hU := (sol.complexPotentialDataU hs).full_log_remainder_of_potential_equations
    hg.1.2 hc0.2 hcz.2 hiU' hi0U hiZU' hg.2.2 he0.2 hcoef.2 ρ hiEU'
  have hsum := add_le_add hV hU
  rw [positiveRadius_integral_eq (fun r => radialSourceWeight r*
      |sol.ratioCentralSourceV hs κ (Real.sqrt ρ) r-sol.ratioCentralSourceV hs κ 0 r-
        ρ*sol.ratioCentralSourceCoefficientV hs κ r|),
    positiveRadius_integral_eq (fun r => radialSourceWeight r*
      |sol.ratioCentralSourceU hs κ (Real.sqrt ρ) r-sol.ratioCentralSourceU hs κ 0 r-
        ρ*sol.ratioCentralSourceCoefficientU hs κ r|)] at hbound
  change radialLogNorm (weightedProfileReal (sol.complexPotentialDataU hs)
        ((sol.ratioCentralDerivative hs κ (Real.sqrt ρ)).1-
          (sol.ratioCentralDerivative hs κ 0).1-ρ • (sol.ratioCentralCoefficient hs κ).1))+
      radialLogNorm (weightedProfileReal (sol.complexPotentialDataV hs)
        ((sol.ratioCentralDerivative hs κ (Real.sqrt ρ)).2-
          (sol.ratioCentralDerivative hs κ 0).2-ρ • (sol.ratioCentralCoefficient hs κ).2)) ≤ _ at hsum
  nlinarith

end RadialShooting

#print axioms RadialShooting.Solution.ratioCentral_full_log_quadratic_remainder
