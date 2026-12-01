import LargeRatioCorrectorVariationDomination
import LargeRatioCorrectorParameterEndpoint
import MatchingLeadingConstants

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector
open RadialPower RadialPower.Matching

/-- The literal endpoint source derivative is integrable and positive;
the actual interior mass derivatives converge to its integral. -/
theorem actual_left_mass_derivative_limit :
    let s := -shootingEndpoint globalSolution
    let F := fun r => r*Real.exp ((globalSolution s).u r)*
      (actualLinearizedSolution globalSolution s).P r
    IntegrableOn F (Ioi 0) ∧ 0 < ∫r in Ioi 0,F r ∧
      Tendsto radialBP atTop (𝓝 (∫r in Ioi 0,F r)) := by
  intro s F
  let G := fun t r : ℝ => r*Real.exp ((globalSolution t).u r)*
    (actualLinearizedSolution globalSolution t).P r
  have hg (t : ℝ) : AEStronglyMeasurable (G t) (volume.restrict (Ioi 0)) :=
    (((continuousOn_id.mul (Real.continuous_exp.comp_continuousOn
      (globalSolution t).equation_u.continuous)).mul
      (actualLinearizedSolution globalSolution t).equation_P.continuous).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hc (r : ℝ) (hr : 0 < r) : Continuous (fun t => G t r) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (solution_family_continuous globalSolution hr.le).1)).mul
      (actual_linearized_parameter_continuous globalSolution hr.le).1
  have ht (r : ℝ) (hr : 0 < r) :
      Tendsto (fun κ => G (massRatioParameter globalSolution κ) r) atTop (𝓝 (F r)) :=
    (hc r hr).continuousAt.tendsto.comp (actual_mass_ratio_parameter_atTop globalSolution)
  obtain ⟨bound,hbi,hb⟩ := prescribed_ratio_variation_density_dominated
  have hFi : IntegrableOn F (Ioi 0) := by
    apply hbi.mono' (hg s)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact le_of_tendsto (ht r hr).norm
      ((eventually_ge_atTop (1:ℝ)).mono fun κ hκ => hb κ hκ r hr)
  have hpos : 0 < ∫r in Ioi 0,F r := integral_pos_on_positive_halfline hFi (fun r hr => by
    have hp := ((actualLinearizedSolution globalSolution s).strict.2.2 r hr).1
    dsimp only [F]
    exact mul_pos (mul_pos hr (Real.exp_pos _)) (by linarith))
  have hlim : Tendsto (fun κ => ∫r in Ioi (0:ℝ),G (massRatioParameter globalSolution κ) r)
      atTop (𝓝 (∫r in Ioi (0:ℝ),F r)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound:=bound)
    · exact Eventually.of_forall (fun κ => hg _)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with κ hκ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact hb κ hκ r hr
    · exact hbi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact ht r hr
  refine ⟨hFi,hpos,?_⟩
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with κ hκ
  have hs := (massRatioParameter_spec globalSolution (zero_lt_one.trans_le hκ)).1
  exact (shooting_mass_derivatives globalSolution hs).2.1.symm

end RadialShooting.LargeRatioCorrector
