import LargeRatioCorrectorActualLambda

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.MatchingConstantLargeRatio
open RadialPower RadialPower.Matching LargeRatioCorrector

/-- Original `prop:Lambda-large-ratio`, for the actual coefficient
function and the actual canonical entire profiles. -/
theorem original_matching_constant_large_ratio :
    ∃C : ℝ, 0 < C ∧ ∀κ : ℝ, 1 ≤ κ →
      let s := massRatioParameter globalSolution κ
      let sol := globalSolution s
      let d := (entireCoefficientMap globalSolution s).2.2
      |s| ≤ C ∧ |d| ≤ C ∧
      (∀r : ℝ, 0 ≤ r → sol.u r ≤ equalProfile r) ∧
      (∀r : ℝ, 1 ≤ r → |sol.v r+radialB κ*Real.log r-d| ≤ C/r^2) ∧
      |radialLambda κ-κ/2| ≤ C := by
  obtain ⟨D,hD,ht⟩ := prescribed_ratio_v_uniform_log_tail
  obtain ⟨B,hB,hL⟩ := actual_radialLambda_large_ratio_bound
  let S := shootingEndpoint globalSolution
  have hS : 0 < S := (finite_mass_parameters_interval globalSolution).1
  refine ⟨S+D+B+64,by positivity,?_⟩
  intro κ hκ s sol d
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hs : |s| < S := by
    have hh := (massRatioParameter_spec globalSolution hκ0).1
    rw [(finite_mass_parameters_interval globalSolution).2] at hh
    exact abs_lt.mpr hh
  have hd : |d| ≤ D := by
    simpa only [d,entireCoefficientMap_eq_integrals] using (ht κ hκ).1
  refine ⟨hs.le.trans (by linarith),hd.trans (by linarith),?_,?_,
    (hL κ hκ).trans (by linarith)⟩
  · intro r hr
    exact (prescribed_ratio_profile_order hκ hr).2.1
  · intro r hr
    have hBe : radialB κ=2*(1+1/κ) := (massRatioParameter_masses globalSolution hκ0).2
    have hh := (ht κ hκ).2 r hr
    change |sol.v r+2*(1+1/κ)*Real.log r-
      (∫t in Ioi (0:ℝ),t*Real.log t*Real.exp (sol.u t))| ≤ 64/r^2 at hh
    rw [hBe]
    have he : d=(∫t in Ioi (0:ℝ),t*Real.log t*Real.exp (sol.u t)) := by
      simp only [d,entireCoefficientMap_eq_integrals,sol]
    rw [he]
    exact hh.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg r))

end RadialShooting.MatchingConstantLargeRatio
