import LargeRatioCorrectorActualAsymptotics
import LargeRatioCorrectorMatchingIdentity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector
open RadialPower RadialPower.Matching

/-- Uniform bounded error for the genuine Λ coefficient. The entire
coefficient offset s, actual correctors, and mass derivatives are retained. -/
theorem actual_radialLambda_large_ratio_bound :
    ∃C:ℝ,0<C ∧ ∀κ:ℝ,1≤κ → |radialLambda κ-κ/2|≤C := by
  obtain ⟨D,CE,hD,hCE,hsource⟩ := prescribed_ratio_source_moment_asymptotics
  obtain ⟨CA,hCA,hfirst⟩ := prescribed_ratio_first_mass_correction_asymptotic
  obtain ⟨CB,hCB,hsecond⟩ := prescribed_ratio_second_mass_correction_bound
  let S := shootingEndpoint globalSolution
  have hS : 0<S := (finite_mass_parameters_interval globalSolution).1
  let C := (S+CE)+(CA+CB)+1
  have hC : 0<C := by dsimp [C];positivity
  obtain ⟨B,hB,hbudget⟩ := lambda_coefficient_budget hD.le hC.le
  refine ⟨B,hB,?_⟩
  intro κ hκ
  have hκ0 : 0<κ := zero_lt_one.trans_le hκ
  let s := massRatioParameter globalSolution κ
  let sol := globalSolution s
  let c := (entireCoefficientMap globalSolution s).2.1
  let d := (entireCoefficientMap globalSolution s).2.2
  let a1 := (correctorMomentFamily globalSolution κ s).1.1
  let b1 := (correctorMomentFamily globalSolution κ s).1.2
  have hs : |s|≤S := by
    have hh := (massRatioParameter_spec globalSolution hκ0).1
    rw [(finite_mass_parameters_interval globalSolution).2] at hh
    exact (abs_lt.mpr hh).le
  have hdata := hsource κ hκ
  have hd : |d|≤D := by
    simpa only [d,entireCoefficientMap_eq_integrals] using hdata.1
  have hc : |c-κ^2|≤C*κ := by
    have he : c-κ^2=s+((∫r in Ioi (0:ℝ),r*Real.log r*Real.exp (sol.v r))-κ^2) := by
      dsimp only [c]
      rw [entireCoefficientMap_eq_integrals]
      dsimp only
      ring
    rw [he]
    have hh := (abs_add_le s ((∫r in Ioi (0:ℝ),r*Real.log r*Real.exp (sol.v r))-κ^2)).trans
      (add_le_add hs hdata.2.2.1)
    apply hh.trans
    dsimp only [C]
    nlinarith [mul_nonneg (show 0≤κ-1 by linarith) hS.le,
      mul_nonneg (show 0≤CA+CB+1 by positivity) hκ0.le]
  have hM : |(a1+κ^2*b1)+2*κ^3|≤C*κ^2 := by
    have ha : |a1+2*κ^3|≤CA*κ^2 := hfirst κ hκ
    have hb : |b1|≤CB := hsecond κ hκ
    have hb' : |κ^2*b1|≤CB*κ^2 := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
      convert! mul_le_mul_of_nonneg_left hb (sq_nonneg κ) using 1
      ring
    have hh := (abs_add_le (a1+2*κ^3) (κ^2*b1)).trans (add_le_add ha hb')
    have he : (a1+κ^2*b1)+2*κ^3=(a1+2*κ^3)+κ^2*b1 := by ring
    rw [he]
    apply hh.trans
    dsimp only [C]
    nlinarith [mul_nonneg (show 0≤S+CE+1 by positivity) (sq_nonneg κ)]
  have hh := hbudget κ c d (a1+κ^2*b1) hκ hd hc hM
  rw [actual_radialLambda_mass_formula hκ0]
  exact hh

end RadialShooting.LargeRatioCorrector
