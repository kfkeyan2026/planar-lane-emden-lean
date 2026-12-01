import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 12000000

noncomputable section

namespace RadialShooting.LargeRatioCorrector

theorem matching_lambda_elimination {k AP BP c d a1 b1 Lam T : ℝ}
    (hk : 0 < k) (hder : AP + k^2 * BP = 0)
    (hu : 2 * (1 + k) * Lam + (AP / (2 * (1 + 1/k))) * T =
      c - a1 / (2 * (1 + 1/k)))
    (hv : 2 * (1 + 1/k) * Lam + (BP / (2 * (1 + 1/k))) * T =
      d - b1 / (2 * (1 + 1/k))) :
    Lam = (c + k^2 * d - (a1 + k^2 * b1) / (2 * (1 + 1/k))) /
      (2 * (1 + k)^2) := by
  have hb : 0 < 2 * (1 + 1/k) := by positivity
  have hq : 0 < 2 * (1 + k)^2 := by positivity
  have hs :
      2 * (1 + k)^2 * Lam =
        c + k^2 * d - (a1 + k^2 * b1) / (2 * (1 + 1/k)) := by
    calc
      2 * (1 + k)^2 * Lam =
          (2 * (1 + k) * Lam + (AP / (2 * (1 + 1/k))) * T) +
          k^2 * (2 * (1 + 1/k) * Lam +
            (BP / (2 * (1 + 1/k))) * T) -
          ((AP + k^2 * BP) / (2 * (1 + 1/k))) * T := by
            field_simp [ne_of_gt hk, ne_of_gt hb]
            ring
      _ = c + k^2 * d -
          (a1 + k^2 * b1) / (2 * (1 + 1/k)) := by
            rw [hu, hv, hder]
            ring
  apply (eq_div_iff (ne_of_gt hq)).2
  simpa only [mul_comm] using hs

theorem lambda_coefficient_budget {D C : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ k c d M : ℝ, 1 ≤ k → |d| ≤ D →
      |c - k^2| ≤ C * k →
      |M + 2 * k^3| ≤ C * k^2 →
      |(c + k^2 * d - M / (2 * (1 + 1/k))) /
        (2 * (1 + k)^2) - k/2| ≤ B := by
  refine ⟨10 + 10 * D + 10 * C, by positivity, ?_⟩
  intro k c d M hk hd hc hM
  have hkpos : 0 < k := by linarith
  have hkp : 0 < 1 + k := by linarith
  have hk2 : 0 ≤ k^2 := sq_nonneg k
  have hkone : k ≤ k^2 := by nlinarith
  have hk2one : 1 ≤ k^2 := by nlinarith
  have hinv : 1/k ≤ 1 := by
    apply (div_le_iff₀ hkpos).2
    linarith

  let b : ℝ := 2 * (1 + 1/k)
  let q : ℝ := 2 * (1 + k)^2
  have hb2 : 2 ≤ b := by
    dsimp [b]
    have : 0 < (1 : ℝ) / k := by positivity
    linarith
  have hb4 : b ≤ 4 := by
    dsimp [b]
    linarith
  have hb : 0 < b := by linarith
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have hqb : 0 < q * b := mul_pos hq hb
  have hq2 : 2 * k^2 ≤ q := by
    dsimp [q]
    nlinarith
  have hscale : 4 * k^2 ≤ q * b := by
    calc
      4 * k^2 = (2 * k^2) * 2 := by ring
      _ ≤ q * b := mul_le_mul hq2 hb2 (by norm_num) (le_of_lt hq)

  have hid :
      (c + k^2 * d - M / b) / q - k/2 =
        (b * (c - k^2) + b * k^2 * d -
          (M + 2 * k^3) - (4 * k^2 + 4 * k + 2)) / (q * b) := by
    dsimp [b, q]
    field_simp [ne_of_gt hkpos, ne_of_gt hkp]
    ring

  have hR : 0 ≤ 4 * k^2 + 4 * k + 2 := by positivity
  have htri :
      |b * (c - k^2) + b * k^2 * d -
        (M + 2 * k^3) - (4 * k^2 + 4 * k + 2)| ≤
      |b * (c - k^2)| + |b * k^2 * d| +
        |M + 2 * k^3| + |4 * k^2 + 4 * k + 2| := by
    have h₁ := abs_add_le (b * (c - k^2)) (b * k^2 * d)
    have h₂ := abs_sub
      (b * (c - k^2) + b * k^2 * d) (M + 2 * k^3)
    have h₃ := abs_sub
      (b * (c - k^2) + b * k^2 * d - (M + 2 * k^3))
      (4 * k^2 + 4 * k + 2)
    linarith
  simp only [abs_mul, abs_of_pos hb, abs_of_nonneg hk2,
    abs_of_nonneg hR] at htri

  have hN :
      |b * (c - k^2) + b * k^2 * d -
        (M + 2 * k^3) - (4 * k^2 + 4 * k + 2)| ≤
      b * (C * k) + b * k^2 * D + C * k^2 +
        (4 * k^2 + 4 * k + 2) := by
    calc
      _ ≤ b * |c - k^2| + b * k^2 * |d| +
          |M + 2 * k^3| + (4 * k^2 + 4 * k + 2) := htri
      _ ≤ _ := by
        gcongr

  have hCk : 0 ≤ C * k := by positivity
  have hDk : 0 ≤ k^2 * D := by positivity
  have hbC : b * (C * k) ≤ 4 * (C * k) :=
    mul_le_mul_of_nonneg_right hb4 hCk
  have hbD : b * k^2 * D ≤ 4 * k^2 * D := by
    have := mul_le_mul_of_nonneg_right hb4 hDk
    nlinarith
  have hCscale : C * k ≤ C * k^2 :=
    mul_le_mul_of_nonneg_left hkone hC
  have hRscale : 4 * k^2 + 4 * k + 2 ≤ 10 * k^2 := by
    nlinarith
  have hNscale :
      |b * (c - k^2) + b * k^2 * d -
        (M + 2 * k^3) - (4 * k^2 + 4 * k + 2)| ≤
      (5 * C + 4 * D + 10) * k^2 := by
    nlinarith

  have hB : 0 ≤ 10 + 10 * D + 10 * C := by positivity
  have hlarge :
      (5 * C + 4 * D + 10) * k^2 ≤
      (10 + 10 * D + 10 * C) * (q * b) := by
    have h₁ := mul_le_mul_of_nonneg_left hscale hB
    have h₂ : (5 * C + 4 * D + 10) * k^2 ≤
        (10 + 10 * D + 10 * C) * (4 * k^2) := by
      have hcoef : 5 * C + 4 * D + 10 ≤
          4 * (10 + 10 * D + 10 * C) := by
        linarith
      have := mul_le_mul_of_nonneg_right hcoef hk2
      nlinarith
    exact h₂.trans h₁

  change |(c + k^2 * d - M / b) / q - k/2| ≤ _
  rw [hid, abs_div, abs_of_pos hqb]
  apply (div_le_iff₀ hqb).2
  exact hNscale.trans hlarge

end RadialShooting.LargeRatioCorrector
