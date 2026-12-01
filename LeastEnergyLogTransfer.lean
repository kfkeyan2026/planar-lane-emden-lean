import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

namespace PlanarPDE.LeastEnergy

theorem quotient_log_budget_to_energy {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {σ P S : ℝ}, 0 < σ → σ ≤ (2 : ℝ) / 3 →
      0 < P → 0 < S →
      1 - σ ≤ P * σ / 2 → P * σ / 2 ≤ 1 →
      |Real.log (S / (c * σ))| ≤ C * σ * Real.log (Real.exp 1 / σ) →
      |Real.log (P * S ^ (1 / (1 - σ)) / (2 * c))| ≤
        K * σ * Real.log (Real.exp 1 / σ) := by
  refine ⟨6 + 3 * |Real.log c| + 3 * C, ?_, ?_⟩
  · have := abs_nonneg (Real.log c)
    linarith
  · intro σ P S hσ hσupper hP hS hxlower hxupper hbudget
    have hden : 0 < 1 - σ := by linarith
    have hx : 0 < P * σ / 2 := by positivity
    have hcs : 0 < c * σ := mul_pos hc hσ
    have hr : 0 < 1 / (1 - σ) := by positivity
    have hrupper : 1 / (1 - σ) ≤ 3 := by
      apply (div_le_iff₀ hden).2
      linarith
    have hrid : 1 / (1 - σ) - 1 = σ * (1 / (1 - σ)) := by
      field_simp
      ring
    have hsr : σ * (1 / (1 - σ)) ≤ 3 * σ := by
      calc
        σ * (1 / (1 - σ)) ≤ σ * 3 :=
          mul_le_mul_of_nonneg_left hrupper hσ.le
        _ = 3 * σ := by ring
    have hinv :
        1 / (P * σ / 2) ≤ 1 / (1 - σ) := by
      apply (div_le_div_iff₀ hx hden).2
      linarith
    have hlogxnonpos : Real.log (P * σ / 2) ≤ 0 :=
      Real.log_nonpos hx.le hxupper
    have hloginv :
        -Real.log (P * σ / 2) ≤ 1 / (P * σ / 2) - 1 := by
      simpa only [one_div, Real.log_inv] using
        Real.log_le_sub_one_of_pos (one_div_pos.mpr hx)
    have hlogx : |Real.log (P * σ / 2)| ≤ 3 * σ := by
      rw [abs_of_nonpos hlogxnonpos]
      calc
        -Real.log (P * σ / 2) ≤ 1 / (P * σ / 2) - 1 := hloginv
        _ ≤ 1 / (1 - σ) - 1 := by linarith
        _ = σ * (1 / (1 - σ)) := hrid
        _ ≤ 3 * σ := hsr
    let L : ℝ := Real.log (Real.exp 1 / σ)
    have hLeq : L = 1 - Real.log σ := by
      dsimp [L]
      rw [Real.log_div (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hσ),
        Real.log_exp]
    have hlogσ : Real.log σ ≤ 0 := by
      apply Real.log_nonpos hσ.le
      linarith
    have hL : 1 ≤ L := by
      rw [hLeq]
      linarith
    have hLnonneg : 0 ≤ L := by linarith
    have habslogσ : |Real.log σ| ≤ L := by
      rw [abs_of_nonpos hlogσ, hLeq]
      linarith
    have hlogcs :
        Real.log (c * σ) = Real.log c + Real.log σ :=
      Real.log_mul (ne_of_gt hc) (ne_of_gt hσ)
    have habslogcs : |Real.log (c * σ)| ≤ (|Real.log c| + 1) * L := by
      calc
        |Real.log (c * σ)| = |Real.log c + Real.log σ| := by rw [hlogcs]
        _ ≤ |Real.log c| + |Real.log σ| := abs_add_le _ _
        _ ≤ |Real.log c| + L := add_le_add (le_refl _) habslogσ
        _ ≤ (|Real.log c| + 1) * L := by
          have hmul : 0 ≤ |Real.log c| * (L - 1) :=
            mul_nonneg (abs_nonneg _) (by linarith)
          nlinarith
    have hlogquot :
        Real.log (S / (c * σ)) =
          Real.log S - (Real.log c + Real.log σ) := by
      rw [Real.log_div (ne_of_gt hS) (ne_of_gt hcs), hlogcs]
    have hlogxid :
        Real.log (P * σ / 2) =
          Real.log P + Real.log σ - Real.log 2 := by
      rw [Real.log_div (ne_of_gt (mul_pos hP hσ)) (by norm_num),
        Real.log_mul (ne_of_gt hP) (ne_of_gt hσ)]
    have henergy :
        Real.log (P * S ^ (1 / (1 - σ)) / (2 * c)) =
          Real.log P + (1 / (1 - σ)) * Real.log S -
            (Real.log 2 + Real.log c) := by
      rw [Real.log_div
          (ne_of_gt (mul_pos hP (Real.rpow_pos_of_pos hS _)))
          (ne_of_gt (mul_pos (by norm_num) hc)),
        Real.log_mul (ne_of_gt hP)
          (ne_of_gt (Real.rpow_pos_of_pos hS _)),
        Real.log_rpow hS,
        Real.log_mul (by norm_num) (ne_of_gt hc)]
    have hidentity :
        Real.log (P * S ^ (1 / (1 - σ)) / (2 * c)) =
          Real.log (P * σ / 2) +
            (σ * (1 / (1 - σ))) * Real.log (c * σ) +
            (1 / (1 - σ)) * Real.log (S / (c * σ)) := by
      rw [henergy, hlogxid, hlogcs, hlogquot]
      field_simp
      ring
    have hmiddle :
        |(σ * (1 / (1 - σ))) * Real.log (c * σ)| ≤
          (3 * σ) * ((|Real.log c| + 1) * L) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hσ.le hr.le)]
      exact mul_le_mul hsr habslogcs (abs_nonneg _)
        (by positivity)
    have hlast :
        |(1 / (1 - σ)) * Real.log (S / (c * σ))| ≤
          3 * (C * σ * L) := by
      rw [abs_mul, abs_of_nonneg hr.le]
      exact mul_le_mul hrupper hbudget (abs_nonneg _) (by norm_num)
    change |Real.log (P * S ^ (1 / (1 - σ)) / (2 * c))| ≤
      (6 + 3 * |Real.log c| + 3 * C) * σ * L
    calc
      |Real.log (P * S ^ (1 / (1 - σ)) / (2 * c))| =
          |Real.log (P * σ / 2) +
            (σ * (1 / (1 - σ))) * Real.log (c * σ) +
            (1 / (1 - σ)) * Real.log (S / (c * σ))| := by
              rw [hidentity]
      _ ≤ |Real.log (P * σ / 2) +
              (σ * (1 / (1 - σ))) * Real.log (c * σ)| +
            |(1 / (1 - σ)) * Real.log (S / (c * σ))| :=
          abs_add_le _ _
      _ ≤ (|Real.log (P * σ / 2)| +
              |(σ * (1 / (1 - σ))) * Real.log (c * σ)|) +
            |(1 / (1 - σ)) * Real.log (S / (c * σ))| :=
          add_le_add (abs_add_le _ _) (le_refl _)
      _ ≤ (3 * σ + (3 * σ) * ((|Real.log c| + 1) * L)) +
            3 * (C * σ * L) :=
          add_le_add (add_le_add hlogx hmiddle) hlast
      _ ≤ (3 * σ * L + (3 * σ) * ((|Real.log c| + 1) * L)) +
            3 * (C * σ * L) := by
          have hbase : 3 * σ ≤ 3 * σ * L := by
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 3 * σ)
          linarith
      _ = (6 + 3 * |Real.log c| + 3 * C) * σ * L := by ring

end PlanarPDE.LeastEnergy
