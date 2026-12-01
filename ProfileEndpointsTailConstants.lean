import ProfileEndpointsMassDistribution
import ReverseBoundedGapArchon

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.ProfileEndpoints
open LargeRatioCorrector RadialPower

/-- The actual named tail constants retain the initial shooting value in
c. Both estimates have a common constant before the prescribed ratio. -/
theorem actual_named_tail_constant_bounds :
    ∃C:ℝ,0 < C ∧ ∀κ:ℝ,1 ≤ κ →
      let coeff:=entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)
      |coeff.2.2-Real.log 4| ≤ C/κ ∧ |coeff.2.1-κ^2| ≤ C*κ := by
  obtain ⟨D,C,hD,hC,hb⟩ := prescribed_ratio_source_moment_asymptotics
  let a := min (Real.exp (-D)) 1
  let S := shootingEndpoint globalSolution
  have ha : 0 < a := lt_min (Real.exp_pos _) zero_lt_one
  have hS : 0 < S := (finite_mass_parameters_interval globalSolution).1
  let B := C/a+C+S+1
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B,hB,?_⟩
  intro κ hκ coeff
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  let s := massRatioParameter globalSolution κ
  let d := actualLogMoment κ
  let c := ∫r in Ioi (0:ℝ),r*Real.log r*Real.exp ((globalSolution s).v r)
  have hd : |d| ≤ D := (hb κ hκ).1
  have he : |Real.exp d-4| ≤ C/κ := (hb κ hκ).2.1
  have hc : |c-κ^2| ≤ C*κ := (hb κ hκ).2.2.1
  have hs : |s| ≤ S := by
    have hj : s∈finiteMassParameters globalSolution := (massRatioParameter_spec globalSolution hκ0).1
    rw [(finite_mass_parameters_interval globalSolution).2] at hj
    exact abs_le.mpr ⟨hj.1.le,hj.2.le⟩
  have hl := ReverseBoundedGap.log_lipschitz_lower ha
    ((min_le_left (Real.exp (-D)) 1).trans
      (Real.exp_le_exp.mpr (abs_le.mp hd).1))
    ((min_le_right (Real.exp (-D)) 1).trans (by norm_num : (1:ℝ)≤4))
  rw [Real.log_exp] at hl
  have hdl : |d-Real.log 4| ≤ (C/a)/κ := by
    calc
      |d-Real.log 4| ≤ |Real.exp d-4|/a := hl
      _ ≤ (C/κ)/a := div_le_div_of_nonneg_right he ha.le
      _ = (C/a)/κ := by ring
  have hcl : |s+c-κ^2| ≤ (C+S)*κ := by
    have hh := abs_add_le s (c-κ^2)
    have hSk := le_mul_of_one_le_right hS.le hκ
    have hid : s+c-κ^2=s+(c-κ^2) := by ring
    rw [hid]
    linarith
  change |(entireCoefficientMap globalSolution s).2.2-Real.log 4| ≤ B/κ ∧
    |(entireCoefficientMap globalSolution s).2.1-κ^2| ≤ B*κ
  rw [entireCoefficientMap_eq_integrals]
  change |d-Real.log 4| ≤ B/κ ∧ |s+c-κ^2| ≤ B*κ
  constructor
  · exact hdl.trans (div_le_div_of_nonneg_right (by dsimp only [B]; linarith) hκ0.le)
  · exact hcl.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [B]; linarith [div_pos hC ha]) hκ0.le)

end RadialShooting.ProfileEndpoints
