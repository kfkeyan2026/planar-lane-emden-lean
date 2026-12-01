import LinearEntireFourVolterra
import RadialVolterraBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse

/-- A finite-interval estimate for a pair of actual regular radial equations. -/
theorem four_pair_difference_bound {D E dD dE f g : ℝ → ℝ}
    (hD : FourRadialEquation D dD f) (hE : FourRadialEquation E dE g)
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
    have hker : Continuous (fun t : ℝ => t / 2 - t ^ 3 / (2 * r ^ 2)) := by fun_prop
    have hfi : IntervalIntegrable (fun t => (t / 2 - t ^ 3 / (2 * r ^ 2))*|f t|) volume 0 r :=
      ((hker.continuousOn.mul hD.continuous_source.abs).mono
        (fun t ht => ht.1)).intervalIntegrable_of_Icc hr.1
    have hgi : IntervalIntegrable (fun t => (t / 2 - t ^ 3 / (2 * r ^ 2))*|g t|) volume 0 r :=
      ((hker.continuousOn.mul hE.continuous_source.abs).mono
        (fun t ht => ht.1)).intervalIntegrable_of_Icc hr.1
    have hui : IntervalIntegrable (fun t => (R*C)*u t) volume 0 r :=
      ((continuousOn_const.mul huc).mono (fun t ht => ht.1)).intervalIntegrable_of_Icc hr.1
    have habs := add_le_add (hD.abs_volterra_bound hrp) (hE.abs_volterra_bound hrp)
    have hint := intervalIntegral.integral_mono_on hr.1 (hfi.add hgi) hui (fun t ht => ?_)
    · rw [intervalIntegral.integral_add hfi hgi] at hint
      dsimp [u] at *
      linarith
    · have hker0 := (FourRadialEquation.kernel_nonneg_le_radius hrp ht).1
      have hkerR : t / 2 - t ^ 3 / (2 * r ^ 2) ≤ R := (FourRadialEquation.kernel_nonneg_le_radius hrp ht).2.trans hr.2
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

/-- Genuine zero initial-value uniqueness for the dimension-four coupled
linear system, using the derived Volterra bound. -/
theorem four_pair_zero_initial {D E dD dE f g : ℝ → ℝ}
    (hD : FourRadialEquation D dD f) (hE : FourRadialEquation E dE g)
    {C : ℝ} (hC : 0 ≤ C) (hD0 : D 0 = 0) (hE0 : E 0 = 0)
    (hsource : ∀ t ≥ 0, |f t|+|g t| ≤ C*(|D t|+|E t|)) :
    ∀ r ≥ 0, D r = 0 ∧ E r = 0 := by
  intro r hr
  have hh := four_pair_difference_bound hD hE hC hr hsource
  simp only [hD0, hE0, abs_zero, add_zero, zero_mul] at hh
  have hd : |D r| = 0 := by linarith [abs_nonneg (D r), abs_nonneg (E r)]
  have he : |E r| = 0 := by linarith [abs_nonneg (D r), abs_nonneg (E r)]
  exact ⟨abs_eq_zero.mp hd, abs_eq_zero.mp he⟩

end RadialPower.LinearInverse
