import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 4000000

open MeasureTheory Set
open scoped Interval

namespace RadialPower.ProjectedLinear

private lemma sign_abs_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

private lemma weighted_integrable
    (g : ℝ → ℝ) (hg : Continuous g)
    (hb : ∀ x, |g x| ≤ 1) (a l u : ℝ) :
    IntervalIntegrable
      (fun x => g x * Real.sign (Real.cos (x - a))) volume l u := by
  have hgm : Measurable g := hg.measurable
  have hcos : Measurable (fun x : ℝ => Real.cos (x - a)) :=
    (Real.continuous_cos.comp (continuous_id.sub continuous_const)).measurable
  have hs : Measurable (fun x : ℝ => Real.sign (Real.cos (x - a))) := by
    unfold Real.sign
    exact Measurable.ite
      (measurableSet_lt hcos measurable_const)
      measurable_const
      (Measurable.ite
        (measurableSet_lt measurable_const hcos)
        measurable_const measurable_const)
  have hm : Measurable
      (fun x : ℝ => g x * Real.sign (Real.cos (x - a))) :=
    hgm.mul hs
  have hn (x : ℝ) :
      ‖g x * Real.sign (Real.cos (x - a))‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hb x) (sign_abs_le_one _)
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume l u :=
    intervalIntegrable_const
  constructor
  · exact hc.1.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hn)
  · exact hc.2.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hn)

theorem intervalIntegrable_cos_sign (a : ℝ) :
    IntervalIntegrable
      (fun θ => Real.cos θ * Real.sign (Real.cos (θ - a)))
      volume 0 (2 * Real.pi) :=
  weighted_integrable Real.cos Real.continuous_cos Real.abs_cos_le_one
    a 0 (2 * Real.pi)

theorem intervalIntegrable_sin_sign (a : ℝ) :
    IntervalIntegrable
      (fun θ => Real.sin θ * Real.sign (Real.cos (θ - a)))
      volume 0 (2 * Real.pi) :=
  weighted_integrable Real.sin Real.continuous_sin Real.abs_sin_le_one
    a 0 (2 * Real.pi)

private lemma base_integrals :
    (∫ t in (-(Real.pi / 2))..(Real.pi + Real.pi / 2),
      Real.cos t * Real.sign (Real.cos t)) = 4 ∧
    (∫ t in (-(Real.pi / 2))..(Real.pi + Real.pi / 2),
      Real.sin t * Real.sign (Real.cos t)) = 0 := by
  let l : ℝ := -(Real.pi / 2)
  let m : ℝ := Real.pi / 2
  let u : ℝ := Real.pi + Real.pi / 2
  have hlm : l ≤ m := by dsimp [l, m]; linarith [Real.pi_pos]
  have hmu : m ≤ u := by dsimp [m, u]; linarith [Real.pi_pos]
  have cp :
      (∫ t in l..m, Real.cos t * Real.sign (Real.cos t)) =
        ∫ t in l..m, Real.cos t := by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    dsimp only
    rw [uIoo_of_le hlm] at ht
    rw [Real.sign_of_pos (Real.cos_pos_of_mem_Ioo ht), mul_one]
  have sp :
      (∫ t in l..m, Real.sin t * Real.sign (Real.cos t)) =
        ∫ t in l..m, Real.sin t := by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    dsimp only
    rw [uIoo_of_le hlm] at ht
    rw [Real.sign_of_pos (Real.cos_pos_of_mem_Ioo ht), mul_one]
  have cn :
      (∫ t in m..u, Real.cos t * Real.sign (Real.cos t)) =
        ∫ t in m..u, -Real.cos t := by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    dsimp only
    rw [uIoo_of_le hmu] at ht
    rw [Real.sign_of_neg
      (Real.cos_neg_of_pi_div_two_lt_of_lt ht.1 ht.2)]
    ring
  have sn :
      (∫ t in m..u, Real.sin t * Real.sign (Real.cos t)) =
        ∫ t in m..u, -Real.sin t := by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    dsimp only
    rw [uIoo_of_le hmu] at ht
    rw [Real.sign_of_neg
      (Real.cos_neg_of_pi_div_two_lt_of_lt ht.1 ht.2)]
    ring
  have ci (v w : ℝ) :
      IntervalIntegrable
        (fun t => Real.cos t * Real.sign (Real.cos t)) volume v w := by
    simpa using weighted_integrable Real.cos Real.continuous_cos
      Real.abs_cos_le_one 0 v w
  have si (v w : ℝ) :
      IntervalIntegrable
        (fun t => Real.sin t * Real.sign (Real.cos t)) volume v w := by
    simpa using weighted_integrable Real.sin Real.continuous_sin
      Real.abs_sin_le_one 0 v w
  constructor
  · change (∫ t in l..u, Real.cos t * Real.sign (Real.cos t)) = 4
    rw [← intervalIntegral.integral_add_adjacent_intervals (ci l m) (ci m u)]
    rw [cp, cn, intervalIntegral.integral_neg]
    simp [l, m, u, Real.sin_add]; ring
  · change (∫ t in l..u, Real.sin t * Real.sign (Real.cos t)) = 0
    rw [← intervalIntegral.integral_add_adjacent_intervals (si l m) (si m u)]
    rw [sp, sn, intervalIntegral.integral_neg]
    simp [l, m, u, Real.cos_add]

private lemma cos_weight_periodic (a : ℝ) :
    Function.Periodic
      (fun t => Real.cos t * Real.sign (Real.cos (t - a)))
      (2 * Real.pi) := by
  intro t
  have h : t + 2 * Real.pi - a = (t - a) + 2 * Real.pi := by ring
  simp only [h, Real.cos_add_two_pi]

private lemma sin_weight_periodic (a : ℝ) :
    Function.Periodic
      (fun t => Real.sin t * Real.sign (Real.cos (t - a)))
      (2 * Real.pi) := by
  intro t
  have h : t + 2 * Real.pi - a = (t - a) + 2 * Real.pi := by ring
  simp only [h, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem integral_cos_sign (a : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.cos θ * Real.sign (Real.cos (θ - a))) =
      4 * Real.cos a := by
  let l : ℝ := -(Real.pi / 2)
  let u : ℝ := Real.pi + Real.pi / 2
  have hp := (cos_weight_periodic a).intervalIntegral_add_eq 0 (l + a)
  have he : l + a + 2 * Real.pi = u + a := by
    dsimp [l, u]
    ring
  simp only [zero_add, he] at hp
  rw [hp, ← intervalIntegral.integral_comp_add_right]
  have hf :
      (fun t : ℝ => Real.cos (t + a) *
        Real.sign (Real.cos (t + a - a))) =
      (fun t => (Real.cos t * Real.sign (Real.cos t)) * Real.cos a -
        (Real.sin t * Real.sign (Real.cos t)) * Real.sin a) := by
    funext t
    rw [add_sub_cancel_right, Real.cos_add]
    ring
  rw [hf]
  have ci :
      IntervalIntegrable
        (fun t => Real.cos t * Real.sign (Real.cos t)) volume l u := by
    simpa using weighted_integrable Real.cos Real.continuous_cos
      Real.abs_cos_le_one 0 l u
  have si :
      IntervalIntegrable
        (fun t => Real.sin t * Real.sign (Real.cos t)) volume l u := by
    simpa using weighted_integrable Real.sin Real.continuous_sin
      Real.abs_sin_le_one 0 l u
  rw [intervalIntegral.integral_sub (ci.mul_const _) (si.mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  change
    (∫ t in (-(Real.pi / 2))..(Real.pi + Real.pi / 2),
      Real.cos t * Real.sign (Real.cos t)) * Real.cos a -
    (∫ t in (-(Real.pi / 2))..(Real.pi + Real.pi / 2),
      Real.sin t * Real.sign (Real.cos t)) * Real.sin a =
    4 * Real.cos a
  rw [base_integrals.1, base_integrals.2]
  ring

theorem integral_sin_sign (a : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * Real.sign (Real.cos (θ - a))) =
      4 * Real.sin a := by
  let l : ℝ := -(Real.pi / 2)
  let u : ℝ := Real.pi + Real.pi / 2
  have hp := (sin_weight_periodic a).intervalIntegral_add_eq 0 (l + a)
  have he : l + a + 2 * Real.pi = u + a := by
    dsimp [l, u]
    ring
  simp only [zero_add, he] at hp
  rw [hp, ← intervalIntegral.integral_comp_add_right]
  have hf :
      (fun t : ℝ => Real.sin (t + a) *
        Real.sign (Real.cos (t + a - a))) =
      (fun t => (Real.sin t * Real.sign (Real.cos t)) * Real.cos a +
        (Real.cos t * Real.sign (Real.cos t)) * Real.sin a) := by
    funext t
    rw [add_sub_cancel_right, Real.sin_add]
    ring
  rw [hf]
  have ci :
      IntervalIntegrable
        (fun t => Real.cos t * Real.sign (Real.cos t)) volume l u := by
    simpa using weighted_integrable Real.cos Real.continuous_cos
      Real.abs_cos_le_one 0 l u
  have si :
      IntervalIntegrable
        (fun t => Real.sin t * Real.sign (Real.cos t)) volume l u := by
    simpa using weighted_integrable Real.sin Real.continuous_sin
      Real.abs_sin_le_one 0 l u
  rw [intervalIntegral.integral_add (si.mul_const _) (ci.mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  change
    (∫ t in (-(Real.pi / 2))..(Real.pi + Real.pi / 2),
      Real.sin t * Real.sign (Real.cos t)) * Real.cos a +
    (∫ t in (-(Real.pi / 2))..(Real.pi + Real.pi / 2),
      Real.cos t * Real.sign (Real.cos t)) * Real.sin a =
    4 * Real.sin a
  rw [base_integrals.2, base_integrals.1]
  ring

end RadialPower.ProjectedLinear
