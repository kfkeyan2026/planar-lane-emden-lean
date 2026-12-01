import Mathlib.Analysis.CStarAlgebra.Matrix

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option warningAsError true

namespace RadialPower.ReducedEquations

theorem two_by_two_negative_scalar_kernel
    {g c e : ℝ}
    (hc : 0 < c)
    (hg : g ≤ -c)
    (_he : 0 ≤ e)
    (hec : 2 * e < c)
    (M : Fin 2 → Fin 2 → ℝ)
    (hM : ∀ i j, |M i j - (if i = j then g else 0)| ≤ e)
    (x : Fin 2 → ℝ)
    (hx : ∀ j, ∑ i : Fin 2, x i * M i j = 0) :
    ∀ i, x i = 0 := by
  let S : ℝ := |x 0| + |x 1|
  have hSnonneg : 0 ≤ S := by
    dsimp [S]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hg_nonpos : g ≤ 0 := by
    linarith
  have hc_abs : c ≤ |g| := by
    rw [abs_of_nonpos hg_nonpos]
    linarith
  have hbound (j : Fin 2) : c * |x j| ≤ e * S := by
    have hdiag :
        (∑ i : Fin 2, x i * (if i = j then g else 0)) = x j * g := by
      simp [mul_ite]
    have hid :
        (∑ i : Fin 2, x i * (M i j - (if i = j then g else 0))) =
          -(x j * g) := by
      calc
        (∑ i : Fin 2, x i * (M i j - (if i = j then g else 0))) =
            (∑ i : Fin 2, x i * M i j) -
              (∑ i : Fin 2, x i * (if i = j then g else 0)) := by
                simp only [mul_sub, Finset.sum_sub_distrib]
        _ = -(x j * g) := by
          rw [hx j, hdiag]
          ring
    have herr :
        |∑ i : Fin 2, x i * (M i j - (if i = j then g else 0))| ≤ e * S := by
      calc
        |∑ i : Fin 2, x i * (M i j - (if i = j then g else 0))| =
            |x 0 * (M 0 j - (if (0 : Fin 2) = j then g else 0)) +
              x 1 * (M 1 j - (if (1 : Fin 2) = j then g else 0))| := by
                rw [Fin.sum_univ_two]
        _ ≤ |x 0 * (M 0 j - (if (0 : Fin 2) = j then g else 0))| +
              |x 1 * (M 1 j - (if (1 : Fin 2) = j then g else 0))| :=
          abs_add_le _ _
        _ = |x 0| * |M 0 j - (if (0 : Fin 2) = j then g else 0)| +
              |x 1| * |M 1 j - (if (1 : Fin 2) = j then g else 0)| := by
                rw [abs_mul, abs_mul]
        _ ≤ |x 0| * e + |x 1| * e := by
          exact add_le_add
            (mul_le_mul (le_refl |x 0|) (hM 0 j)
              (abs_nonneg _) (abs_nonneg _))
            (mul_le_mul (le_refl |x 1|) (hM 1 j)
              (abs_nonneg _) (abs_nonneg _))
        _ = e * S := by
          dsimp [S]
          ring
    calc
      c * |x j| ≤ |g| * |x j| :=
        mul_le_mul_of_nonneg_right hc_abs (abs_nonneg _)
      _ = |∑ i : Fin 2, x i * (M i j - (if i = j then g else 0))| := by
        rw [hid, abs_neg, abs_mul]
        ring
      _ ≤ e * S := herr
  have hsum : c * S ≤ (2 * e) * S := by
    have h0 := hbound 0
    have h1 := hbound 1
    dsimp [S] at *
    nlinarith
  have hSzero : S = 0 := by
    by_contra hne
    have hSpos : 0 < S := lt_of_le_of_ne hSnonneg (Ne.symm hne)
    have hgap : 0 < c - 2 * e := by
      linarith [_he]
    have hprod : 0 < (c - 2 * e) * S := mul_pos hgap hSpos
    nlinarith
  have hx0 : x 0 = 0 := by
    apply abs_eq_zero.mp
    dsimp [S] at hSzero
    linarith [abs_nonneg (x 0), abs_nonneg (x 1)]
  have hx1 : x 1 = 0 := by
    apply abs_eq_zero.mp
    dsimp [S] at hSzero
    linarith [abs_nonneg (x 0), abs_nonneg (x 1)]
  intro i
  fin_cases i
  · exact hx0
  · exact hx1

end RadialPower.ReducedEquations
