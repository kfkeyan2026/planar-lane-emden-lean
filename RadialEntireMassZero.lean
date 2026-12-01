import RadialEntireMassOpen

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

def equalProfile (r : ℝ) : ℝ := -2*Real.log (1+r^2/8)
def equalSlope (r : ℝ) : ℝ := -4*r/(8+r^2)

theorem equalProfile_derivative (r : ℝ) :
    HasDerivAt equalProfile (equalSlope r) r := by
  have hp : 0 < 1+r^2/8 := by positivity
  have hh := (((hasDerivAt_id r).pow 2).div_const 8).const_add 1
  have hh' := (hh.log hp.ne').const_mul (-2)
  convert! hh' using 1
  dsimp [equalSlope]
  field_simp
  ring

theorem equalProfile_exp (r : ℝ) :
    Real.exp (equalProfile r) = 64/(8+r^2)^2 := by
  have hp : 0 < 1+r^2/8 := by positivity
  have he : equalProfile r = -(Real.log (1+r^2/8)+Real.log (1+r^2/8)) := by
    dsimp [equalProfile]; ring
  rw [he,Real.exp_neg,Real.exp_add,Real.exp_log hp]
  field_simp
  ring

theorem equalSlope_derivative (r : ℝ) :
    HasDerivAt equalSlope ((4*r^2-32)/(8+r^2)^2) r := by
  have hn : 8+r^2 ≠ 0 := ne_of_gt (by positivity)
  have hh := ((hasDerivAt_id r).const_mul (-4)).div
    (((hasDerivAt_id r).pow 2).const_add 8) hn
  convert! hh using 1
  dsimp
  ring

theorem equalProfile_equation :
    RegularEquation equalProfile equalSlope (fun r => -Real.exp (equalProfile r)) where
  continuous := (continuous_iff_continuousAt.mpr
    (fun r => (equalProfile_derivative r).continuousAt)).continuousOn
  continuous_slope := (continuous_iff_continuousAt.mpr
    (fun r => (equalSlope_derivative r).continuousAt)).continuousOn
  continuous_source := (continuous_neg.comp (Real.continuous_exp.comp
    (continuous_iff_continuousAt.mpr (fun r => (equalProfile_derivative r).continuousAt)))).continuousOn
  derivative := fun r _ => equalProfile_derivative r
  equation := by
    intro r hr
    convert equalSlope_derivative r using 1
    rw [equalProfile_exp]
    dsimp [equalSlope]
    field_simp [hr.ne']
    ring

def equalSolution : Solution 0 where
  u := equalProfile
  v := equalProfile
  du := equalSlope
  dv := equalSlope
  equation_u := equalProfile_equation
  equation_v := equalProfile_equation
  initial_u := by simp [equalProfile]
  initial_v := by simp [equalProfile]
  initial_du := by simp [equalSlope]
  initial_dv := by simp [equalSlope]

theorem equalSolution_finite_mass : FiniteMass equalSolution := by
  apply equalSolution.finite_mass_of_fluxes (R := 4) (by norm_num)
  · rw [← equalSolution.negative_equation_u.flux (by norm_num : (0:ℝ) ≤ 4)]
    norm_num [equalSolution,equalSlope]
  · rw [← equalSolution.negative_equation_v.flux (by norm_num : (0:ℝ) ≤ 4)]
    norm_num [equalSolution,equalSlope]

theorem solution_zero_finite_mass (sol : Solution 0) : FiniteMass sol := by
  have he := solution_unique sol equalSolution
  have hi := equalSolution_finite_mass
  constructor
  · apply hi.1.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [(he r hr.le).1]
  · apply hi.2.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [(he r hr.le).2]

theorem zero_mem_finite_mass_parameters (family : ∀ s, Solution s) :
    0 ∈ finiteMassParameters family := solution_zero_finite_mass (family 0)

end RadialShooting

#print axioms RadialShooting.equalProfile_derivative
#print axioms RadialShooting.equalProfile_exp
#print axioms RadialShooting.equalSlope_derivative
#print axioms RadialShooting.equalProfile_equation
#print axioms RadialShooting.equalSolution_finite_mass
#print axioms RadialShooting.solution_zero_finite_mass
#print axioms RadialShooting.zero_mem_finite_mass_parameters
