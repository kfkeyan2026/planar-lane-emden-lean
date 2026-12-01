import LargeRatioCorrectorRightVariationDomination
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
theorem actual_right_mass_derivative_limit :
    let s := shootingEndpoint globalSolution
    let F := fun r => r*Real.exp ((globalSolution s).v r)*
      (actualLinearizedSolution globalSolution s).Q r
    IntegrableOn F (Ioi 0) ∧ 0 < ∫r in Ioi 0,F r ∧
      Tendsto (fun κ => -radialAP κ) (𝓝[>] 0) (𝓝 (∫r in Ioi 0,F r)) := by
  intro s F
  let G := fun t r : ℝ => r*Real.exp ((globalSolution t).v r)*
    (actualLinearizedSolution globalSolution t).Q r
  have hg (t : ℝ) : AEStronglyMeasurable (G t) (volume.restrict (Ioi 0)) :=
    (((continuousOn_id.mul (Real.continuous_exp.comp_continuousOn
      (globalSolution t).equation_v.continuous)).mul
      (actualLinearizedSolution globalSolution t).equation_Q.continuous).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hc (r : ℝ) (hr : 0 < r) : Continuous (fun t => G t r) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (solution_family_continuous globalSolution hr.le).2)).mul
      (actual_linearized_parameter_continuous globalSolution hr.le).2
  have ht (r : ℝ) (hr : 0 < r) :
      Tendsto (fun κ => G (massRatioParameter globalSolution κ) r) (𝓝[>] 0) (𝓝 (F r)) :=
    (hc r hr).continuousAt.tendsto.comp (actual_mass_ratio_parameter_atZero globalSolution)
  obtain ⟨bound,hbi,hb⟩ := prescribed_small_ratio_variation_density_dominated
  have hsmall : ∀ᶠ κ : ℝ in 𝓝[>] 0, 0<κ ∧ κ≤1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num : (0:ℝ)<1))] with κ hκ hκ1
    exact ⟨hκ,hκ1⟩
  have hFi : IntegrableOn F (Ioi 0) := by
    apply hbi.mono' (hg s)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact le_of_tendsto (ht r hr).norm
      (hsmall.mono fun κ hκ => hb κ hκ.1 hκ.2 r hr)
  have hpos : 0 < ∫r in Ioi 0,F r := integral_pos_on_positive_halfline hFi (fun r hr => by
    have hp := ((actualLinearizedSolution globalSolution s).strict.2.2 r hr).2.1
    dsimp only [F]
    exact mul_pos (mul_pos hr (Real.exp_pos _)) (by linarith))
  have hlim : Tendsto (fun κ => ∫r in Ioi (0:ℝ),G (massRatioParameter globalSolution κ) r)
      (𝓝[>] 0) (𝓝 (∫r in Ioi (0:ℝ),F r)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound:=bound)
    · exact Eventually.of_forall (fun κ => hg _)
    · filter_upwards [hsmall] with κ hκ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact hb κ hκ.1 hκ.2 r hr
    · exact hbi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact ht r hr
  refine ⟨hFi,hpos,?_⟩
  apply hlim.congr'
  filter_upwards [hsmall] with κ hκ
  have hs := (massRatioParameter_spec globalSolution hκ.1).1
  have hh := (shooting_mass_derivatives globalSolution hs).1
  change radialAP κ = -(∫r in Ioi (0:ℝ),G (massRatioParameter globalSolution κ) r) at hh
  linarith

end RadialShooting.LargeRatioCorrector
