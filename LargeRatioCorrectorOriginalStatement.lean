import LargeRatioCorrectorActualT

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector
open RadialPower RadialPower.Matching

/-- Original proposition `prop:first-corrector-large-ratio`: one constant
controls the actual first corrector and both actual mass corrections.
The final little-o remainder uses the original right-endpoint integral. -/
theorem original_first_corrector_large_ratio :
    ∃C : ℝ, 0 < C ∧
      (∀κ : ℝ, ∀hκ : 1 ≤ κ,
        let sol := globalSolution (massRatioParameter globalSolution κ)
        let hm : FiniteMass sol := (massRatioParameter_spec globalSolution
          (zero_lt_one.trans_le hκ)).1
        let L := firstCorrector sol hm κ
        (∀r : ℝ, 1 ≤ r → |L.X r| ≤ C*(1+Real.log r)^4 ∧
          |L.Y r| ≤ C*(1+Real.log r)) ∧
        |(correctorMomentFamily globalSolution κ
          (massRatioParameter globalSolution κ)).1.2| ≤ C ∧
        |(correctorMomentFamily globalSolution κ
          (massRatioParameter globalSolution κ)).1.1+2*κ^3| ≤ C*κ^2) ∧
      IntegrableOn (fun r : ℝ => r*
        Real.exp ((globalSolution (shootingEndpoint globalSolution)).v r)*
        (actualLinearizedSolution globalSolution (shootingEndpoint globalSolution)).Q r)
        (Ioi 0) ∧
      0 < endpointDerivative ∧
      Tendsto (fun κ => (radialT κ+2*κ/endpointDerivative)/κ) atTop (𝓝 0) := by
  obtain ⟨Cg,hCg,hg⟩ := prescribed_ratio_corrector_uniform_growth
  obtain ⟨Cb,hCb,hb⟩ := prescribed_ratio_second_mass_correction_bound
  obtain ⟨Ca,hCa,ha⟩ := prescribed_ratio_first_mass_correction_asymptotic
  refine ⟨Cg+Cb+Ca,by positivity,?_,actual_right_mass_derivative_limit.1,
    endpointDerivative_pos,actual_radialT_normalized_remainder_limit⟩
  intro κ hκ sol hm L
  refine ⟨?_,(hb κ hκ).trans (by linarith),?_⟩
  · intro r hr
    have hh := hg κ hκ r hr
    have hl : 0 ≤ 1+Real.log r := by
      have hlog := Real.log_nonneg hr
      linarith
    exact ⟨hh.1.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hl 4)),
      hh.2.trans (mul_le_mul_of_nonneg_right (by linarith) hl)⟩
  · exact (ha κ hκ).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg κ))

end RadialShooting.LargeRatioCorrector
