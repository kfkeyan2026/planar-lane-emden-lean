import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 12000000

noncomputable section

open Set Filter
open scoped Topology Uniformity

namespace RadialShooting.LargeRatioCorrector

theorem continuous_slope_of_uniform_difference_quotient
    {f g B : ℝ → ℝ} (hf : Continuous f) (hB : Continuous B)
    (hB0 : ∀ x, 0 ≤ B x)
    (he : ∀ x h : ℝ, h ≠ 0 → |h| ≤ 1 →
      |(f (x+h)-f x)/h-g x| ≤ B x*|h|) : Continuous g := by
  refine continuous_iff_continuousAt.mpr ?_
  intro x₀
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let C : ℝ := B x₀ + 1
  have hC : 0 < C := by
    dsimp [C]
    linarith [hB0 x₀]
  let h : ℝ := min 1 (ε / (6 * C))
  have hhpos : 0 < h := by
    dsimp [h]
    exact lt_min zero_lt_one (div_pos hε (by positivity))
  have hhne : h ≠ 0 := ne_of_gt hhpos
  have hh1 : |h| ≤ 1 := by
    rw [abs_of_pos hhpos]
    exact min_le_left _ _
  have hCh : C * h ≤ ε / 6 := by
    have ht : h ≤ ε / (6 * C) := min_le_right _ _
    have hm : h * (6 * C) ≤ ε :=
      (le_div_iff₀ (by positivity : 0 < 6 * C)).mp ht
    nlinarith
  let q : ℝ → ℝ := fun x => (f (x + h) - f x) / h
  have hq : Continuous q := by
    exact ((hf.comp (continuous_id.add continuous_const)).sub hf).div_const h
  obtain ⟨δB, hδB, hlocalB⟩ :=
    Metric.continuousAt_iff.mp (hB.continuousAt) 1 zero_lt_one
  obtain ⟨δq, hδq, hlocalq⟩ :=
    Metric.continuousAt_iff.mp (hq.continuousAt) (ε / 3) (by positivity)
  refine ⟨min δB δq, lt_min hδB hδq, ?_⟩
  intro x hx
  have hxB : dist x x₀ < δB :=
    lt_of_lt_of_le hx (min_le_left _ _)
  have hxq : dist x x₀ < δq :=
    lt_of_lt_of_le hx (min_le_right _ _)
  have hBx : B x ≤ C := by
    have ht := hlocalB hxB
    rw [Real.dist_eq] at ht
    have hu := (abs_lt.mp ht).2
    dsimp [C]
    linarith
  have herror : ∀ y : ℝ, B y ≤ C → |q y - g y| ≤ ε / 6 := by
    intro y hy
    have ht : |q y - g y| ≤ B y * h := by
      simpa only [q, abs_of_pos hhpos] using he y h hhne hh1
    exact ht.trans ((mul_le_mul_of_nonneg_right hy hhpos.le).trans hCh)
  have hex : |g x - q x| ≤ ε / 6 := by
    rw [abs_sub_comm]
    exact herror x hBx
  have he₀ : |q x₀ - g x₀| ≤ ε / 6 := by
    apply herror
    dsimp [C]
    linarith
  have hmiddle : |q x - q x₀| < ε / 3 := by
    simpa only [Real.dist_eq] using hlocalq hxq
  rw [Real.dist_eq]
  have ht₁ := abs_sub_le (g x) (q x) (g x₀)
  have ht₂ := abs_sub_le (q x) (q x₀) (g x₀)
  linarith

end RadialShooting.LargeRatioCorrector
