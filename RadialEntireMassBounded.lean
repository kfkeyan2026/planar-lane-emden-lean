import RadialEntireMassZero
import RadialVolterraReconstruction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace RadialShooting

theorem Solution.unit_lower_u {s r : ℝ} (sol : Solution s) (hr : r ∈ Icc 0 1) :
    s-1 ≤ sol.u r := by
  by_cases hz : r=0
  · subst r
    rw [sol.initial_u]
    linarith
  have hp : 0<r := lt_of_le_of_ne hr.1 (Ne.symm hz)
  have hb := potential_quadratic_bound sol.equation_u.continuous_source hr (M := 1) (by
    intro t ht
    rw [abs_neg,abs_of_pos (Real.exp_pos _)]
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr
      ((sol.decrease_and_tendsto.2.2.1 t ht.1).2))
  have he := sol.equation_u.volterra hp
  rw [sol.initial_u,← potential_volterra sol.equation_u.continuous_source hp] at he
  have ha := (abs_le.mp hb).1
  nlinarith [hr.2,mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]

theorem Solution.large_parameter_flux {s : ℝ} (sol : Solution s)
    (hs : 1+Real.log 16 ≤ s) : 8 ≤ -sol.dv 1 := by
  have hi : IntervalIntegrable (fun r => r*Real.exp (sol.u r)) volume 0 1 :=
    ((continuousOn_id.mul (Real.continuous_exp.comp_continuousOn sol.equation_u.continuous)).mono
      (fun r (hr : r ∈ Icc 0 1) => hr.1)).intervalIntegrable_of_Icc (by norm_num)
  have hh := intervalIntegral.integral_mono_on (f := fun r : ℝ => r*16) (show (0:ℝ) ≤ 1 by norm_num)
    ((continuous_id.mul continuous_const).intervalIntegrable 0 1) hi (fun r hr => ?_)
  · have hf := sol.negative_equation_v.flux (by norm_num : (0:ℝ) ≤ 1)
    change 1*(-sol.dv 1) = ∫ r in 0..1,r*Real.exp (sol.u r) at hf
    rw [intervalIntegral.integral_mul_const,integral_id] at hh
    norm_num at hh hf
    linarith
  · have he : (16:ℝ) ≤ Real.exp (sol.u r) := by
      rw [← Real.exp_log (by norm_num : (0:ℝ)<16)]
      exact Real.exp_le_exp.mpr (by linarith [sol.unit_lower_u hr])
    exact mul_le_mul_of_nonneg_left he hr.1

theorem Solution.large_parameter_tail {s r : ℝ} (sol : Solution s)
    (hs : 1+Real.log 16 ≤ s) (hr : 1 ≤ r) :
    r*Real.exp (sol.v r) ≤ r^(-7:ℝ) := by
  have hr0 : 0<r := lt_of_lt_of_le zero_lt_one hr
  have hh := sol.negative_equation_v.log_lower (fun t _ => (Real.exp_pos _).le)
    (R := 1) (by norm_num) hr
  simp only [one_mul,div_one] at hh
  have hd := sol.large_parameter_flux hs
  have hv := (sol.decrease_and_tendsto.2.2.1 1 (by norm_num)).2
  have hl : 0 ≤ Real.log r := Real.log_nonneg hr
  have hb : sol.v r ≤ -8*Real.log r := by nlinarith
  calc
    _ ≤ r*Real.exp (-8*Real.log r) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) hr0.le
    _ = r^(-7:ℝ) := by
      rw [Real.rpow_def_of_pos hr0]
      conv_lhs => lhs; rw [←Real.exp_log hr0]
      rw [←Real.exp_add]
      congr 1
      ring

theorem Solution.not_finite_mass_of_large {s : ℝ} (sol : Solution s)
    (hs : 1+Real.log 16 ≤ s) : ¬ FiniteMass sol := by
  intro hi
  have hsmall : (∫ r in (0:ℝ)..1,r*Real.exp (sol.v r)) ≤ 1/2 := by
    have hci : IntervalIntegrable (fun r => r*Real.exp (sol.v r)) volume 0 1 :=
      ((continuousOn_id.mul (Real.continuous_exp.comp_continuousOn sol.equation_v.continuous)).mono
      (fun r (hr : r ∈ Icc 0 1) => hr.1)).intervalIntegrable_of_Icc (by norm_num : (0:ℝ)≤1)
    have hh := intervalIntegral.integral_mono_on (g := fun r : ℝ => r) (show (0:ℝ)≤1 by norm_num) hci
      (continuous_id.intervalIntegrable 0 1) (fun r hr => ?_)
    · norm_num only [integral_id,one_pow,zero_pow (by norm_num : (2:ℕ)≠0),sub_zero] at hh
      exact hh
    · have he : Real.exp (sol.v r) ≤ 1 := by
        simpa only [Real.exp_zero] using Real.exp_le_exp.mpr
          ((sol.decrease_and_tendsto.2.2.1 r hr.1).2)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he hr.1
  have htail : (∫ r in Ioi (1:ℝ),r*Real.exp (sol.v r)) ≤ 1/6 := by
    have hh := setIntegral_mono_on (hi.2.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1)))
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-7:ℝ)< -1) (by norm_num : (0:ℝ)<1))
      measurableSet_Ioi (fun r hr => sol.large_parameter_tail hs hr.le)
    have he := integral_Ioi_rpow_of_lt (by norm_num : (-7:ℝ)< -1) (by norm_num : (0:ℝ)<1)
    norm_num only [Real.one_rpow,neg_add_cancel_left,show (-7:ℝ)+1 = -6 by norm_num] at he
    linarith
  have hid := intervalIntegral.integral_interval_add_Ioi hi.2
    (hi.2.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1)))
  have hm := (sol.finite_mass_identity hi.1 hi.2).1
  linarith

theorem finite_mass_parameters_bddAbove (family : ∀ s, Solution s) :
    BddAbove (finiteMassParameters family) := by
  refine ⟨1+Real.log 16,?_⟩
  intro s hs
  exact le_of_lt (lt_of_not_ge (fun h => (family s).not_finite_mass_of_large h hs))

end RadialShooting

#print axioms RadialShooting.Solution.unit_lower_u
#print axioms RadialShooting.Solution.large_parameter_flux
#print axioms RadialShooting.Solution.large_parameter_tail
#print axioms RadialShooting.Solution.not_finite_mass_of_large
#print axioms RadialShooting.finite_mass_parameters_bddAbove
