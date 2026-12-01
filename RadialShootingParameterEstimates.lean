import RadialShootingUniqueness
import Mathlib.Topology.MetricSpace.Lipschitz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

/-- This assumes actual solutions exist for all initial values, but does not
assume any regularity in the parameter. That regularity is the conclusion. -/
theorem solution_family_continuous (family : ∀ s : ℝ, Solution s)
    {r : ℝ} (hr : 0 ≤ r) :
    Continuous (fun s => (family s).u r) ∧ Continuous (fun s => (family s).v r) := by
  have hloc (A : ℝ) :
      LipschitzOnWith ⟨Real.exp ((1+Real.exp A)*r^2), (Real.exp_pos _).le⟩
        (fun s => (family s).u r) (Iic A) ∧
      LipschitzOnWith ⟨Real.exp ((1+Real.exp A)*r^2), (Real.exp_pos _).le⟩
        (fun s => (family s).v r) (Iic A) := by
    constructor <;> apply LipschitzOnWith.of_dist_le_mul
    · intro s hs t ht
      have hh := solution_lipschitz (family t) (family s) ht hs hr
      simp only [Real.dist_eq]
      change |(family s).u r-(family t).u r| ≤
        Real.exp ((1+Real.exp A)*r^2)*|s-t|
      nlinarith [abs_nonneg ((family s).v r-(family t).v r)]
    · intro s hs t ht
      have hh := solution_lipschitz (family t) (family s) ht hs hr
      simp only [Real.dist_eq]
      change |(family s).v r-(family t).v r| ≤
        Real.exp ((1+Real.exp A)*r^2)*|s-t|
      nlinarith [abs_nonneg ((family s).u r-(family t).u r)]
  constructor <;> apply continuous_iff_continuousAt.mpr <;> intro s
  · exact (hloc (s+1)).1.continuousOn.continuousAt (Iic_mem_nhds (by linarith))
  · exact (hloc (s+1)).2.continuousOn.continuousAt (Iic_mem_nhds (by linarith))

/-- A uniform first-order remainder estimate, proved from the derivative of exp.
The harmless constant is one rather than the sharp one half. -/
lemma exp_remainder_bound {x y A : ℝ} (hx : x ≤ A) (hy : y ≤ A) :
    |Real.exp y-Real.exp x-Real.exp x*(y-x)| ≤ Real.exp A*|y-x|^2 := by
  have hd (t : ℝ) : HasDerivAt (fun t => Real.exp t-Real.exp x-Real.exp x*(t-x))
      (Real.exp t-Real.exp x) t := by
    convert! ((Real.hasDerivAt_exp t).sub_const (Real.exp x)).sub
      (((hasDerivAt_id t).sub_const x).const_mul (Real.exp x)) using 1
    ring
  have hh := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := Real.exp A*|y-x|) (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => ?_) (left_mem_uIcc) (right_mem_uIcc)
  · simpa [Real.norm_eq_abs, pow_two, mul_assoc] using hh
  · rw [Real.norm_eq_abs]
    have htA : t ≤ A := (mem_uIcc.mp ht).elim
      (fun h => h.2.trans hy) (fun h => h.2.trans hx)
    exact (exp_difference_le htA hx).trans
      (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc ht) (Real.exp_pos A).le)

/-- Constant scalar multiplication preserves the actual radial ODE. -/
lemma RegularEquation.const_mul {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) (c : ℝ) :
    RegularEquation (fun r => c*w r) (fun r => c*dw r) (fun r => c*f r) where
  continuous := continuousOn_const.mul h.continuous
  continuous_slope := continuousOn_const.mul h.continuous_slope
  continuous_source := continuousOn_const.mul h.continuous_source
  derivative := fun r hr => (h.derivative r hr).const_mul c
  equation := by
    intro r hr
    convert! (h.equation r hr).const_mul c using 1
    ring

/-- An inhomogeneous Volterra-Gronwall bound. Source control is required only
on the finite interval in question; no bound on the conclusion is assumed. -/
theorem pair_forcing_bound {D E dD dE f g : ℝ → ℝ}
    (hD : RegularEquation D dD f) (hE : RegularEquation E dE g)
    {C H R : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hsource : ∀ t ∈ Icc 0 R, |f t|+|g t| ≤ C*(|D t|+|E t|)+H) :
    |D R|+|E R| ≤ (|D 0|+|E 0|+R^2*H)*Real.exp (C*R^2) := by
  let u := fun t => |D t|+|E t|
  have huc : ContinuousOn u (Ici 0) := hD.continuous.abs.add hE.continuous.abs
  have hineq : ∀ r ∈ Icc 0 R,
      u r ≤ u 0+R^2*H+∫ t in 0..r, (R*C)*u t := by
    intro r hr
    by_cases hr0 : r=0
    · subst r
      simp only [intervalIntegral.integral_same, add_zero]
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hH)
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
    have hint := intervalIntegral.integral_mono_on hr.1 (hfi.add hgi)
      (hui.add (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => R*H) volume 0 r))
      (fun t ht => ?_)
    · rw [intervalIntegral.integral_add hfi hgi,
        intervalIntegral.integral_add hui intervalIntegrable_const] at hint
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
      have hRH : r*(R*H) ≤ R^2*H := by
        have h := mul_le_mul_of_nonneg_right hr.2 (mul_nonneg hR hH)
        nlinarith
      dsimp [u] at *
      linarith
    · have hker0 := (radial_log_kernel_bound hrp ht).1
      have hkerR : t*Real.log (r/t) ≤ R := (radial_kernel_le_radius hrp ht).trans hr.2
      have hh := mul_le_mul_of_nonneg_left (hsource t ⟨ht.1,ht.2.trans hr.2⟩) hker0
      have hh' := mul_le_mul_of_nonneg_right hkerR
        (add_nonneg (mul_nonneg hC (add_nonneg (abs_nonneg (D t)) (abs_nonneg (E t)))) hH)
      dsimp [u]
      nlinarith
  have hh := integral_gronwall hR (huc.mono (fun t ht => ht.1)) continuousOn_const
    (fun _ _ => mul_nonneg hR hC) hineq
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hh
  convert! hh using 1
  congr 2
  ring

end RadialShooting

#print axioms RadialShooting.solution_family_continuous
#print axioms RadialShooting.exp_remainder_bound
#print axioms RadialShooting.pair_forcing_bound
