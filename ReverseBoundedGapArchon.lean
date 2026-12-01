import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace RadialPower.ReverseBoundedGap

private lemma ordered_log_bounds {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hyx : y ≤ x) :
    0 ≤ Real.log x - Real.log y ∧
      y * (Real.log x - Real.log y) ≤ x - y ∧
      x - y ≤ x * (Real.log x - Real.log y) := by
  have h₁ : Real.log x - Real.log y ≤ x / y - 1 := by
    simpa only [Real.log_div (ne_of_gt hx) (ne_of_gt hy)] using
      (Real.log_le_sub_one_of_pos (div_pos hx hy))
  have h₂ : Real.log y - Real.log x ≤ y / x - 1 := by
    simpa only [Real.log_div (ne_of_gt hy) (ne_of_gt hx)] using
      (Real.log_le_sub_one_of_pos (div_pos hy hx))
  have e₁ : (x / y - 1) * y = x - y := by
    field_simp
  have e₂ : (y / x - 1) * x = y - x := by
    field_simp
  have h₃ := mul_le_mul_of_nonneg_right h₁ (le_of_lt hy)
  have h₄ := mul_le_mul_of_nonneg_right h₂ (le_of_lt hx)
  rw [e₁] at h₃
  rw [e₂] at h₄
  have hn : 0 ≤ Real.log x - Real.log y := by
    nlinarith
  exact ⟨hn, by nlinarith, by nlinarith⟩

lemma log_lipschitz_lower {A B a : ℝ}
    (ha : 0 < a) (hA : a ≤ A) (hB : a ≤ B) :
    abs (Real.log A - Real.log B) ≤ abs (A - B) / a := by
  have hAp : 0 < A := lt_of_lt_of_le ha hA
  have hBp : 0 < B := lt_of_lt_of_le ha hB
  rcases le_total B A with hBA | hAB
  · obtain ⟨hn, hu, _⟩ := ordered_log_bounds hAp hBp hBA
    rw [abs_of_nonneg hn, abs_of_nonneg (sub_nonneg.mpr hBA)]
    apply (le_div_iff₀ ha).2
    nlinarith
  · obtain ⟨hn, hu, _⟩ := ordered_log_bounds hBp hAp hAB
    rw [abs_sub_comm (Real.log A) (Real.log B), abs_sub_comm A B]
    rw [abs_of_nonneg hn, abs_of_nonneg (sub_nonneg.mpr hAB)]
    apply (le_div_iff₀ ha).2
    nlinarith

lemma gap_bound_of_height_bound {p q A B a ell C L : ℝ}
    (hp : 1 ≤ p)
    (ha : 0 < a)
    (hA : a ≤ A)
    (hB : a ≤ B)
    (hell : 0 < ell)
    (hlog : ell ≤ Real.log A)
    (_hC : 0 ≤ C)
    (_hL : 0 ≤ L)
    (hheight : p * abs (A - B) ≤ C)
    (hratio : abs (Real.log (q / p)) ≤ L)
    (hid : (q - p) * Real.log A +
      (p + 1) * (Real.log A - Real.log B) = Real.log (q / p)) :
    abs (q - p) ≤ (L + 2 * C / a) / ell := by
  have hp₀ : 0 ≤ p := by linarith
  have hp₁ : 0 < p + 1 := by linarith
  have hlog₀ : 0 < Real.log A := lt_of_lt_of_le hell hlog
  have ht₀ : 0 ≤ abs (Real.log A - Real.log B) := abs_nonneg _
  have hlip := log_lipschitz_lower ha hA hB
  have hscaled :
      abs (Real.log A - Real.log B) * a ≤ abs (A - B) :=
    (le_div_iff₀ ha).1 hlip
  have hscaledp := mul_le_mul_of_nonneg_left hscaled hp₀
  have hpt : p * abs (Real.log A - Real.log B) ≤ C / a := by
    apply (le_div_iff₀ ha).2
    nlinarith
  have htwo :
      (p + 1) * abs (Real.log A - Real.log B) ≤ 2 * C / a := by
    calc
      (p + 1) * abs (Real.log A - Real.log B) ≤
          2 * (p * abs (Real.log A - Real.log B)) := by
            nlinarith
      _ ≤ 2 * (C / a) :=
        mul_le_mul_of_nonneg_left hpt (by norm_num)
      _ = 2 * C / a := by ring
  have heq :
      (q - p) * Real.log A =
        Real.log (q / p) - (p + 1) * (Real.log A - Real.log B) := by
    linarith
  have htriangle :
      abs (q - p) * Real.log A ≤
        L + (p + 1) * abs (Real.log A - Real.log B) := by
    calc
      abs (q - p) * Real.log A =
          abs ((q - p) * Real.log A) := by
            rw [abs_mul, abs_of_pos hlog₀]
      _ = abs (Real.log (q / p) -
          (p + 1) * (Real.log A - Real.log B)) := by rw [heq]
      _ ≤ abs (Real.log (q / p)) +
          abs ((p + 1) * (Real.log A - Real.log B)) := by
            simpa only [sub_zero, zero_sub, abs_neg] using
              (abs_sub_le (Real.log (q / p)) 0
                ((p + 1) * (Real.log A - Real.log B)))
      _ = abs (Real.log (q / p)) +
          (p + 1) * abs (Real.log A - Real.log B) := by
            rw [abs_mul, abs_of_pos hp₁]
      _ ≤ L + (p + 1) * abs (Real.log A - Real.log B) :=
        add_le_add hratio (le_refl _)
  have hmain : abs (q - p) * Real.log A ≤ L + 2 * C / a :=
    htriangle.trans (add_le_add (le_refl L) htwo)
  have hellmul := mul_le_mul_of_nonneg_left hlog (abs_nonneg (q - p))
  apply (le_div_iff₀ hell).2
  exact hellmul.trans hmain

private lemma height_le_upper_mul_log {A B M : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hAM : A ≤ M) (hBM : B ≤ M) :
    abs (A - B) ≤ M * abs (Real.log A - Real.log B) := by
  rcases le_total B A with hBA | hAB
  · obtain ⟨hn, _, hl⟩ := ordered_log_bounds hA hB hBA
    rw [abs_of_nonneg (sub_nonneg.mpr hBA), abs_of_nonneg hn]
    exact hl.trans (mul_le_mul_of_nonneg_right hAM hn)
  · obtain ⟨hn, _, hl⟩ := ordered_log_bounds hB hA hAB
    rw [abs_sub_comm A B, abs_sub_comm (Real.log A) (Real.log B)]
    rw [abs_of_nonneg (sub_nonneg.mpr hAB), abs_of_nonneg hn]
    exact hl.trans (mul_le_mul_of_nonneg_right hBM hn)

lemma height_bound_of_gap_bound {p q A B M D L K : ℝ}
    (hp : 1 ≤ p)
    (hA : 0 < A)
    (hB : 0 < B)
    (hAM : A ≤ M)
    (hBM : B ≤ M)
    (hD : 0 ≤ D)
    (_hL : 0 ≤ L)
    (_hK : 0 ≤ K)
    (hgap : abs (q - p) ≤ D)
    (hlog : abs (Real.log A) ≤ K)
    (hratio : abs (Real.log (q / p)) ≤ L)
    (hid : (q - p) * Real.log A +
      (p + 1) * (Real.log A - Real.log B) = Real.log (q / p)) :
    p * abs (A - B) ≤ M * (L + D * K) := by
  have hp₀ : 0 ≤ p := by linarith
  have hp₁ : 0 < p + 1 := by linarith
  have hM₀ : 0 ≤ M := (le_of_lt hA).trans hAM
  have hprod : abs (q - p) * abs (Real.log A) ≤ D * K := by
    calc
      abs (q - p) * abs (Real.log A) ≤ D * abs (Real.log A) :=
        mul_le_mul_of_nonneg_right hgap (abs_nonneg _)
      _ ≤ D * K := mul_le_mul_of_nonneg_left hlog hD
  have heq :
      (p + 1) * (Real.log A - Real.log B) =
        Real.log (q / p) - (q - p) * Real.log A := by
    linarith
  have hdiff :
      (p + 1) * abs (Real.log A - Real.log B) ≤ L + D * K := by
    calc
      (p + 1) * abs (Real.log A - Real.log B) =
          abs ((p + 1) * (Real.log A - Real.log B)) := by
            rw [abs_mul, abs_of_pos hp₁]
      _ = abs (Real.log (q / p) - (q - p) * Real.log A) := by rw [heq]
      _ ≤ abs (Real.log (q / p)) + abs ((q - p) * Real.log A) := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          (abs_sub_le (Real.log (q / p)) 0 ((q - p) * Real.log A))
      _ = abs (Real.log (q / p)) +
          abs (q - p) * abs (Real.log A) := by rw [abs_mul]
      _ ≤ L + D * K := add_le_add hratio hprod
  have hpdiff : p * abs (Real.log A - Real.log B) ≤ L + D * K := by
    nlinarith [abs_nonneg (Real.log A - Real.log B)]
  have hheight := height_le_upper_mul_log hA hB hAM hBM
  calc
    p * abs (A - B) ≤ p * (M * abs (Real.log A - Real.log B)) :=
      mul_le_mul_of_nonneg_left hheight hp₀
    _ = M * (p * abs (Real.log A - Real.log B)) := by ring
    _ ≤ M * (L + D * K) := mul_le_mul_of_nonneg_left hpdiff hM₀

end RadialPower.ReverseBoundedGap
