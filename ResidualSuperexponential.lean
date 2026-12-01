import Mathlib

set_option autoImplicit false

noncomputable section

namespace RadialPower.Residual

theorem uniform_superexponential
    (C k0 M : ℝ) (hC : 0 ≤ C) (hk0 : 0 < k0) (hM : 0 ≤ M) :
    ∃ P : ℝ, 0 < P ∧
      ∀ p kappa : ℝ, P ≤ p → k0 ≤ kappa →
        2 ≤ p ∧
        2 ≤ kappa * p ∧
        0 ≤ C / p ∧
        C / p ≤ 1 ∧
        p * Real.rpow (C / p) (kappa * p - 1) ≤ Real.exp (-M * p) := by
  let a : ℝ := 2 * (M + 2) / k0
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have haeq : a * k0 = 2 * (M + 2) := by
    dsimp [a]
    field_simp [ne_of_gt hk0]
  refine ⟨max 2 (max (2 / k0) (C * Real.exp a)), ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
  · intro p kappa hpP hkappa
    have hp2 : 2 ≤ p :=
      le_trans (le_max_left _ _) hpP
    have hpmin : 2 / k0 ≤ p :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpP
    have hpC : C * Real.exp a ≤ p :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpP
    have hp : 0 < p := by linarith
    have hk0p : 2 ≤ k0 * p := by
      have h := (div_le_iff₀ hk0).mp hpmin
      nlinarith
    have hkp : k0 * p ≤ kappa * p :=
      mul_le_mul_of_nonneg_right hkappa (le_of_lt hp)
    have hkp2 : 2 ≤ kappa * p := le_trans hk0p hkp
    have hb0 : 0 ≤ C / p := div_nonneg hC (le_of_lt hp)
    have hCsmall : C ≤ p * Real.exp (-a) := by
      calc
        C = (C * Real.exp a) * Real.exp (-a) := by
          rw [mul_assoc, ← Real.exp_add]
          simp
        _ ≤ p * Real.exp (-a) :=
          mul_le_mul_of_nonneg_right hpC (le_of_lt (Real.exp_pos _))
    have hb : C / p ≤ Real.exp (-a) := by
      apply (div_le_iff₀ hp).mpr
      simpa [mul_comm] using hCsmall
    have hb1 : C / p ≤ 1 := by
      calc
        C / p ≤ Real.exp (-a) := hb
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    have hq : 0 ≤ kappa * p - 1 := by linarith
    have hqbound : k0 * p / 2 ≤ kappa * p - 1 := by
      linarith
    have heq : a * (k0 * p / 2) = (M + 2) * p := by
      calc
        a * (k0 * p / 2) = (a * k0) * p / 2 := by ring
        _ = (M + 2) * p := by rw [haeq]; ring
    have hdec : -a * (kappa * p - 1) ≤ -(M + 2) * p := by
      have h := mul_le_mul_of_nonneg_left hqbound (le_of_lt ha)
      rw [heq] at h
      linarith
    have hpow :
        Real.rpow (C / p) (kappa * p - 1) ≤
          Real.exp (-(M + 2) * p) := by
      calc
        Real.rpow (C / p) (kappa * p - 1) ≤
            Real.rpow (Real.exp (-a)) (kappa * p - 1) :=
          Real.rpow_le_rpow hb0 hb hq
        _ = Real.exp (-a * (kappa * p - 1)) := by
          change (Real.exp (-a)) ^ (kappa * p - 1) =
            Real.exp (-a * (kappa * p - 1))
          rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        _ ≤ Real.exp (-(M + 2) * p) :=
          Real.exp_le_exp.mpr hdec
    have hpexp : p ≤ Real.exp p := by
      have h := Real.add_one_le_exp p
      linarith
    refine ⟨hp2, hkp2, hb0, hb1, ?_⟩
    calc
      p * Real.rpow (C / p) (kappa * p - 1) ≤
          p * Real.exp (-(M + 2) * p) :=
        mul_le_mul_of_nonneg_left hpow (le_of_lt hp)
      _ ≤ Real.exp p * Real.exp (-(M + 2) * p) :=
        mul_le_mul_of_nonneg_right hpexp (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-(M + 1) * p) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-M * p) :=
        Real.exp_le_exp.mpr (by nlinarith)

end RadialPower.Residual
