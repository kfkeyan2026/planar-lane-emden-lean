import EndpointRadialExistence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialShooting

theorem regularEquation_quadratic (M : ℝ) :
    RegularEquation (fun r => M*r^2/4) (fun r => M*r/2) (fun _ => M) where
  continuous := by fun_prop
  continuous_slope := by fun_prop
  continuous_source := by fun_prop
  derivative := by
    intro r _
    convert! (((hasDerivAt_id r).pow 2).const_mul M).div_const 4 using 1
    simp only [id_eq]
    ring
  equation := by
    intro r hr
    convert! ((hasDerivAt_id r).const_mul M).div_const 2 using 1
    simp only [mul_one]
    field_simp
    ring

theorem RegularEquation.quadratic_upper {w dw f : ℝ → ℝ} (h : RegularEquation w dw f)
    {M : ℝ} (hf : ∀ t ≥ 0, f t ≤ M) {r : ℝ} (hr : 0 ≤ r) :
    w r ≤ w 0+M*r^2/4 := by
  have hh := ((regularEquation_quadratic M).sub h).monotone_of_source_nonneg
    (fun t ht => sub_nonneg.mpr (hf t ht))
  have h0 := hh (show (0:ℝ)∈Ici 0 by simp) hr hr
  dsimp at h0
  nlinarith

end RadialShooting

namespace EndpointRadial

theorem Solution.quadratic_bounds {tau : ℝ} (sol : Solution tau) (htau : 0 ≤ tau) :
    ∀ r ≥ 0, -r^2/4 ≤ sol.z r ∧ sol.z r ≤ 0 ∧
      -tau*r^2/4 ≤ sol.w r ∧ sol.w r ≤ 0 := by
  intro r hr
  have hcz := sol.central_bounds htau r hr
  have hz := sol.equation_z.neg.quadratic_upper (M:=1) (fun t ht => ?_) hr
  · have hw := sol.equation_w.neg.quadratic_upper (M:=tau) (fun t ht => ?_) hr
    · change -sol.z r ≤ -sol.z 0+1*r^2/4 at hz
      change -sol.w r ≤ -sol.w 0+tau*r^2/4 at hw
      rw [sol.initial_z] at hz
      rw [sol.initial_w] at hw
      exact ⟨by linarith,hcz.1,by linarith,hcz.2⟩
    · simp only [neg_neg]
      have he := Real.exp_le_one_iff.mpr (sol.central_bounds htau t ht).1
      nlinarith [mul_le_mul_of_nonneg_left he htau]
  · simp only [neg_neg]
    exact Real.exp_le_one_iff.mpr (sol.central_bounds htau t ht).2

def gaussianSolution : Solution 0 where
  z := fun r => -(1*r^2/4)
  w := fun r => 0*r^2/4
  dz := fun r => -(1*r/2)
  dw := fun r => 0*r/2
  equation_z := (regularEquation_quadratic 1).neg.congr_source (by intro r _; simp)
  equation_w := (regularEquation_quadratic 0).congr_source (by intro r _; simp)
  initial_z := by norm_num
  initial_w := by norm_num
  initial_dz := by norm_num
  initial_dw := by norm_num

theorem solution_zero (sol : Solution 0) : ∀ r ≥ 0, sol.z r = -r^2/4 ∧ sol.w r=0 := by
  intro r hr
  have hh := solution_unique (by norm_num : (0:ℝ)≤0) sol gaussianSolution r hr
  simpa only [gaussianSolution,one_mul,zero_mul,zero_div,neg_div] using hh

end EndpointRadial

#print axioms RadialShooting.regularEquation_quadratic
#print axioms RadialShooting.RegularEquation.quadratic_upper
#print axioms EndpointRadial.Solution.quadratic_bounds
#print axioms EndpointRadial.gaussianSolution
#print axioms EndpointRadial.solution_zero
