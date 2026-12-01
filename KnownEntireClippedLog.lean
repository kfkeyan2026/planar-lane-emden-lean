import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 8000000

noncomputable section

open Set Filter
open scoped Topology

namespace PlanarPDE.KnownEntire

def clippedLogRemainder (x y : ℂ) : ℝ :=
  Real.log (max 1 ‖x - y‖) - Real.log (1 + ‖x‖)

theorem clipped_log_remainder_bound (x y : ℂ) :
    |clippedLogRemainder x y| ≤ Real.log (1 + ‖y‖) + Real.log 2 := by
  let a : ℝ := max 1 ‖x - y‖
  let X : ℝ := 1 + ‖x‖
  let Y : ℝ := 1 + ‖y‖
  have hx0 := norm_nonneg x
  have hy0 := norm_nonneg y
  have ha1 : 1 ≤ a := le_max_left _ _
  have hda : ‖x - y‖ ≤ a := le_max_right _ _
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hX : 0 < X := by dsimp [X]; positivity
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hd : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
  have hx : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    calc
      ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
  have haXY : a ≤ X * Y := by
    dsimp [a, X, Y]
    apply max_le
    · nlinarith [mul_nonneg hx0 hy0]
    · nlinarith [mul_nonneg hx0 hy0]
  have hXaY : X ≤ a * (2 * Y) := by
    have hprod : 0 ≤ (a - 1) * ‖y‖ :=
      mul_nonneg (sub_nonneg.mpr ha1) hy0
    dsimp [X, Y]
    nlinarith
  have hu : Real.log a - Real.log X ≤ Real.log Y := by
    have h := Real.log_le_log ha haXY
    rw [Real.log_mul (ne_of_gt hX) (ne_of_gt hY)] at h
    linarith
  have hl :
      -(Real.log Y + Real.log 2) ≤ Real.log a - Real.log X := by
    have h := Real.log_le_log hX hXaY
    rw [Real.log_mul (ne_of_gt ha)
      (mul_ne_zero (by norm_num) (ne_of_gt hY)),
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hY)] at h
    linarith
  have hlog2 : 0 ≤ Real.log (2 : ℝ) :=
    Real.log_nonneg (by norm_num)
  change |Real.log a - Real.log X| ≤ Real.log Y + Real.log 2
  exact abs_le.mpr ⟨hl, by linarith⟩

theorem clipped_log_remainder_tendsto {ι : Type*} {l : Filter ι}
    {x : ι → ℂ} (hx : Tendsto (fun i => ‖x i‖) l atTop) (y : ℂ) :
    Tendsto (fun i => clippedLogRemainder (x i) y) l (𝓝 0) := by
  let a : ι → ℝ := fun i => max 1 ‖x i - y‖
  let X : ι → ℝ := fun i => 1 + ‖x i‖
  have hX : ∀ i, 0 < X i := by
    intro i
    dsimp [X]
    positivity
  have ha : ∀ i, 0 < a i := by
    intro i
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound : ∀ i, |a i - X i| ≤ ‖y‖ + 1 := by
    intro i
    have hx0 := norm_nonneg (x i)
    have hy0 := norm_nonneg y
    have hd : ‖x i - y‖ ≤ ‖x i‖ + ‖y‖ := norm_sub_le _ _
    have hn : ‖x i‖ ≤ ‖x i - y‖ + ‖y‖ := by
      calc
        ‖x i‖ = ‖(x i - y) + y‖ := by rw [sub_add_cancel]
        _ ≤ ‖x i - y‖ + ‖y‖ := norm_add_le _ _
    have hda : ‖x i - y‖ ≤ a i := le_max_right _ _
    have hau : a i ≤ ‖x i‖ + ‖y‖ + 1 := by
      dsimp [a]
      exact max_le (by linarith) (by linarith)
    apply abs_le.mpr
    dsimp [X]
    constructor
    · linarith
    · linarith
  have hratio : Tendsto (fun i => a i / X i) l (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hevent :
        ∀ᶠ i in l, (‖y‖ + 1) / ε + 1 ≤ ‖x i‖ :=
      hx.eventually (eventually_ge_atTop ((‖y‖ + 1) / ε + 1))
    filter_upwards [hevent] with i hi
    have hc : ε * ((‖y‖ + 1) / ε) = ‖y‖ + 1 := by
      field_simp
    have hsmall : ‖y‖ + 1 < ε * X i := by
      dsimp [X]
      nlinarith
    have hid : a i / X i - 1 = (a i - X i) / X i := by
      field_simp [ne_of_gt (hX i)]
    rw [Real.dist_eq, hid, abs_div, abs_of_pos (hX i)]
    apply (div_lt_iff₀ (hX i)).mpr
    exact lt_of_le_of_lt (hbound i) hsmall
  have hlog :
      Tendsto (fun i => Real.log (a i / X i)) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio
  have heq :
      (fun i => clippedLogRemainder (x i) y) =
        (fun i => Real.log (a i / X i)) := by
    funext i
    change Real.log (a i) - Real.log (X i) =
      Real.log (a i / X i)
    exact (Real.log_div (ne_of_gt (ha i)) (ne_of_gt (hX i))).symm
  rw [heq]
  exact hlog

end PlanarPDE.KnownEntire
