import RadialShootingClassical
import RadialVolterraBound
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

lemma exp_difference_le {x y A : ℝ} (hx : x ≤ A) (hy : y ≤ A) :
    |Real.exp x-Real.exp y| ≤ Real.exp A*|x-y| := by
  have h := (convex_Iic A).norm_image_sub_le_of_norm_hasDerivWithin_le (C := Real.exp A)
    (fun t (_ : t ∈ Iic A) => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    (fun t (ht : t ∈ Iic A) => ?_) hy hx
  · simpa only [Real.norm_eq_abs] using h
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ht

lemma radial_kernel_le_radius {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc 0 r) :
    t*Real.log (r/t) ≤ r := by
  by_cases ht0 : t = 0
  · simp [ht0, hr.le]
  have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hh := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hr htp)) htp.le
  have hid : t*(r/t-1) = r-t := by field_simp
  rw [hid] at hh
  linarith [ht.1]

lemma RegularEquation.abs_volterra_bound {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) {r : ℝ} (hr : 0 < r) :
    |w r| ≤ |w 0| + ∫ t in 0..r, (t*Real.log (r/t))*|f t| := by
  rw [h.volterra hr]
  apply (abs_add_le _ _).trans
  apply add_le_add_right
  apply (intervalIntegral.abs_integral_le_integral_abs hr.le).trans_eq
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hr.le] at ht
  change |t*Real.log (r/t)*f t| = (t*Real.log (r/t))*|f t|
  rw [abs_mul, abs_of_nonneg (radial_log_kernel_bound hr ht).1]

/-- A finite-interval estimate for a pair of actual regular radial equations. -/
theorem pair_difference_bound {D E dD dE f g : ℝ → ℝ}
    (hD : RegularEquation D dD f) (hE : RegularEquation E dE g)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hsource : ∀ t ≥ 0, |f t|+|g t| ≤ C*(|D t|+|E t|)) :
    |D R|+|E R| ≤ (|D 0|+|E 0|)*Real.exp (C*R^2) := by
  let u := fun t => |D t|+|E t|
  have huc : ContinuousOn u (Ici 0) := hD.continuous.abs.add hE.continuous.abs
  have hineq : ∀ r ∈ Icc 0 R, u r ≤ u 0 + ∫ t in 0..r, (R*C)*u t := by
    intro r hr
    by_cases hr0 : r = 0
    · subst r
      simp
    have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    have hker := radial_log_kernel_continuous hrp
    have hfi : IntervalIntegrable (fun t => (t*Real.log (r/t))*|f t|) volume 0 r :=
      ((hker.continuousOn.mul hD.continuous_source.abs).mono
        (fun t ht => ht.1)).intervalIntegrable_of_Icc hr.1
    have hgi : IntervalIntegrable (fun t => (t*Real.log (r/t))*|g t|) volume 0 r :=
      ((hker.continuousOn.mul hE.continuous_source.abs).mono
        (fun t ht => ht.1)).intervalIntegrable_of_Icc hr.1
    have hui : IntervalIntegrable (fun t => (R*C)*u t) volume 0 r :=
      ((continuousOn_const.mul huc).mono (fun t ht => ht.1)).intervalIntegrable_of_Icc hr.1
    have habs := add_le_add (hD.abs_volterra_bound hrp) (hE.abs_volterra_bound hrp)
    have hint := intervalIntegral.integral_mono_on hr.1 (hfi.add hgi) hui (fun t ht => ?_)
    · rw [intervalIntegral.integral_add hfi hgi] at hint
      dsimp [u] at *
      linarith
    · have hker0 := (radial_log_kernel_bound hrp ht).1
      have hkerR : t*Real.log (r/t) ≤ R := (radial_kernel_le_radius hrp ht).trans hr.2
      have hh := mul_le_mul_of_nonneg_left (hsource t ht.1) hker0
      have hh' := mul_le_mul_of_nonneg_right hkerR
        (mul_nonneg hC (add_nonneg (abs_nonneg (D t)) (abs_nonneg (E t))))
      dsimp [u]
      nlinarith
  have hh := integral_gronwall hR (huc.mono (fun t ht => ht.1)) continuousOn_const
    (fun _ _ => mul_nonneg hR hC) hineq
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hh
  convert! hh using 1
  congr 2
  ring

/-- Quantitative initial-value dependence for actual Liouville solutions on
each finite radial interval. The exponential-source bounds are derived from
the ODE's already proved central upper bounds. -/
theorem solution_lipschitz {s₁ s₂ A r : ℝ} (sol₁ : Solution s₁) (sol₂ : Solution s₂)
    (hs₁ : s₁ ≤ A) (hs₂ : s₂ ≤ A) (hr : 0 ≤ r) :
    |sol₂.u r-sol₁.u r|+|sol₂.v r-sol₁.v r| ≤
      |s₂-s₁| * Real.exp ((1+Real.exp A)*r^2) := by
  have hb₁ := sol₁.decrease_and_tendsto
  have hb₂ := sol₂.decrease_and_tendsto
  have hD := sol₂.equation_u.sub sol₁.equation_u
  have hE := sol₂.equation_v.sub sol₁.equation_v
  have hh := pair_difference_bound hD hE (C := 1+Real.exp A)
    (by positivity) hr (fun t ht => ?_)
  · simpa only [sol₂.initial_u, sol₁.initial_u, sol₂.initial_v, sol₁.initial_v,
      sub_self, abs_zero, add_zero] using hh
  · have hU := exp_difference_le ((hb₂.2.2.1 t ht).1.trans hs₂)
      ((hb₁.2.2.1 t ht).1.trans hs₁)
    have hV := exp_difference_le (hb₂.2.2.1 t ht).2 (hb₁.2.2.1 t ht).2
    rw [Real.exp_zero, one_mul] at hV
    have hnU : |sol₂.u t-sol₁.u t| ≥ 0 := abs_nonneg _
    have hnV : |sol₂.v t-sol₁.v t| ≥ 0 := abs_nonneg _
    simp only [neg_sub_neg, abs_sub_comm (Real.exp (sol₁.v t)),
      abs_sub_comm (Real.exp (sol₁.u t))]
    nlinarith [mul_nonneg (Real.exp_pos A).le hnV]

/-- Uniqueness on the half-line follows from the actual Volterra equations. -/
theorem solution_unique {s : ℝ} (sol₁ sol₂ : Solution s) :
    ∀ r ≥ 0, sol₁.u r = sol₂.u r ∧ sol₁.v r = sol₂.v r := by
  intro r hr
  have hh := solution_lipschitz sol₁ sol₂ le_rfl le_rfl hr
  simp only [sub_self, abs_zero, zero_mul] at hh
  have hu : |sol₂.u r-sol₁.u r| = 0 := by
    have hv := abs_nonneg (sol₂.v r-sol₁.v r)
    have hupos := abs_nonneg (sol₂.u r-sol₁.u r)
    linarith
  have hv : |sol₂.v r-sol₁.v r| = 0 := by
    have hupos := abs_nonneg (sol₂.u r-sol₁.u r)
    have hvpos := abs_nonneg (sol₂.v r-sol₁.v r)
    linarith
  exact ⟨(sub_eq_zero.mp (abs_eq_zero.mp hu)).symm,
    (sub_eq_zero.mp (abs_eq_zero.mp hv)).symm⟩

end RadialShooting

#print axioms RadialShooting.pair_difference_bound
#print axioms RadialShooting.solution_lipschitz
#print axioms RadialShooting.solution_unique
