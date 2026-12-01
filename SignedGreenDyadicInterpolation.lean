import Mathlib

set_option autoImplicit false

namespace RadialPower.SignedGreen

theorem smoothing_exact
    {delta tau A B : ℝ} (hdelta : 0 < delta) (htau : 0 < tau) :
    A * delta ^ ((7 : ℝ) / 4) / (tau * delta ^ ((3 : ℝ) / 2)) +
        B * delta ^ (-(9 : ℝ) / 4) *
          (2 * (tau * delta ^ ((3 : ℝ) / 2))) ^ ((3 : ℝ) / 4) *
          (tau * delta ^ ((3 : ℝ) / 2)) =
      (A / tau) * delta ^ ((1 : ℝ) / 4) +
        (B * (2 : ℝ) ^ ((3 : ℝ) / 4) * tau ^ ((7 : ℝ) / 4)) *
          delta ^ ((3 : ℝ) / 8) := by
  have hfirst :
      A * delta ^ ((7 : ℝ) / 4) / (tau * delta ^ ((3 : ℝ) / 2)) =
        (A / tau) * delta ^ ((1 : ℝ) / 4) := by
    calc
      _ = (A / tau) *
          (delta ^ ((7 : ℝ) / 4) / delta ^ ((3 : ℝ) / 2)) := by
            simp only [div_eq_mul_inv, mul_inv_rev]
            ring
      _ = (A / tau) * delta ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_sub hdelta]
            norm_num
  have hinner :
      (2 * (tau * delta ^ ((3 : ℝ) / 2))) ^ ((3 : ℝ) / 4) =
        (2 : ℝ) ^ ((3 : ℝ) / 4) *
          (tau ^ ((3 : ℝ) / 4) * delta ^ ((9 : ℝ) / 8)) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
      (le_of_lt (mul_pos htau (Real.rpow_pos_of_pos hdelta _)))]
    rw [Real.mul_rpow htau.le (Real.rpow_nonneg hdelta.le _)]
    rw [← Real.rpow_mul hdelta.le]
    norm_num
  have ht :
      tau ^ ((3 : ℝ) / 4) * tau = tau ^ ((7 : ℝ) / 4) := by
    calc
      _ = tau ^ ((3 : ℝ) / 4) * tau ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      _ = tau ^ ((3 : ℝ) / 4 + 1) := (Real.rpow_add htau _ _).symm
      _ = tau ^ ((7 : ℝ) / 4) := by norm_num
  have hd :
      delta ^ (-(9 : ℝ) / 4) * delta ^ ((9 : ℝ) / 8) *
          delta ^ ((3 : ℝ) / 2) =
        delta ^ ((3 : ℝ) / 8) := by
    rw [← Real.rpow_add hdelta, ← Real.rpow_add hdelta]
    norm_num
  have hsecond :
      B * delta ^ (-(9 : ℝ) / 4) *
          (2 * (tau * delta ^ ((3 : ℝ) / 2))) ^ ((3 : ℝ) / 4) *
          (tau * delta ^ ((3 : ℝ) / 2)) =
        (B * (2 : ℝ) ^ ((3 : ℝ) / 4) * tau ^ ((7 : ℝ) / 4)) *
          delta ^ ((3 : ℝ) / 8) := by
    rw [hinner]
    calc
      _ = (B * (2 : ℝ) ^ ((3 : ℝ) / 4)) *
          (tau ^ ((3 : ℝ) / 4) * tau) *
          (delta ^ (-(9 : ℝ) / 4) * delta ^ ((9 : ℝ) / 8) *
            delta ^ ((3 : ℝ) / 2)) := by ring
      _ = _ := by rw [ht, hd]
  rw [hfirst, hsecond]

theorem smoothing_bound
    {delta tau A B : ℝ}
    (hdelta : 0 < delta) (hdelta_one : delta ≤ 1)
    (htau : 0 < tau) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A * delta ^ ((7 : ℝ) / 4) / (tau * delta ^ ((3 : ℝ) / 2)) +
        B * delta ^ (-(9 : ℝ) / 4) *
          (2 * (tau * delta ^ ((3 : ℝ) / 2))) ^ ((3 : ℝ) / 4) *
          (tau * delta ^ ((3 : ℝ) / 2)) ≤
      (A / tau + B * (2 : ℝ) ^ ((3 : ℝ) / 4) *
        tau ^ ((7 : ℝ) / 4)) * delta ^ ((1 : ℝ) / 4) := by
  have hlog : Real.log delta ≤ 0 :=
    Real.log_nonpos hdelta.le hdelta_one
  have hpower :
      delta ^ ((3 : ℝ) / 8) ≤ delta ^ ((1 : ℝ) / 4) := by
    rw [Real.rpow_def_of_pos hdelta, Real.rpow_def_of_pos hdelta]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hcoefficient :
      0 ≤ B * (2 : ℝ) ^ ((3 : ℝ) / 4) * tau ^ ((7 : ℝ) / 4) :=
    mul_nonneg
      (mul_nonneg hB (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg htau.le _)
  rw [smoothing_exact hdelta htau, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_refl _) (div_nonneg hA htau.le))
    (mul_le_mul_of_nonneg_left hpower hcoefficient)

noncomputable def delta_n (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem delta_n_pos (n : ℕ) : 0 < delta_n n := by
  unfold delta_n
  exact pow_pos (by norm_num) n

theorem delta_n_le_one (n : ℕ) : delta_n n ≤ 1 := by
  induction n with
  | zero => norm_num [delta_n]
  | succ n ih =>
      have hn : 0 < delta_n n := delta_n_pos n
      change (1 / 2 : ℝ) ^ (n + 1) ≤ 1
      rw [pow_succ]
      change delta_n n * (1 / 2 : ℝ) ≤ 1
      nlinarith

theorem dyadic_ratio_pos :
    0 < (1 / 2 : ℝ) ^ ((1 : ℝ) / 4) :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem dyadic_ratio_lt_one :
    (1 / 2 : ℝ) ^ ((1 : ℝ) / 4) < 1 := by
  have hlog : Real.log (1 / 2 : ℝ) < 0 :=
    Real.log_neg (by norm_num) (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc
    Real.exp (Real.log (1 / 2 : ℝ) * ((1 : ℝ) / 4)) <
        Real.exp 0 := by
      apply Real.exp_lt_exp.mpr
      nlinarith
    _ = 1 := Real.exp_zero

theorem summable_dyadic_quarter :
    Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ n) ^ ((1 : ℝ) / 4)) := by
  have habs : |(1 / 2 : ℝ) ^ ((1 : ℝ) / 4)| < 1 := by
    rw [abs_of_pos dyadic_ratio_pos]
    exact dyadic_ratio_lt_one
  have hgeom := summable_geometric_of_abs_lt_one habs
  simpa only [Real.rpow_pow_comm
    (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hgeom

theorem summable_delta_n_quarter :
    Summable (fun n : ℕ => delta_n n ^ ((1 : ℝ) / 4)) := by
  simpa only [delta_n] using summable_dyadic_quarter

theorem dyadic_smoothing_bound
    {tau A B : ℝ} (htau : 0 < tau) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (n : ℕ) :
    A * delta_n n ^ ((7 : ℝ) / 4) /
          (tau * delta_n n ^ ((3 : ℝ) / 2)) +
        B * delta_n n ^ (-(9 : ℝ) / 4) *
          (2 * (tau * delta_n n ^ ((3 : ℝ) / 2))) ^ ((3 : ℝ) / 4) *
          (tau * delta_n n ^ ((3 : ℝ) / 2)) ≤
      (A / tau + B * (2 : ℝ) ^ ((3 : ℝ) / 4) *
        tau ^ ((7 : ℝ) / 4)) * delta_n n ^ ((1 : ℝ) / 4) :=
  smoothing_bound (delta_n_pos n) (delta_n_le_one n) htau hA hB

end RadialPower.SignedGreen
