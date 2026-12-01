import ReducedTwoMatrixKernel

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open scoped BigOperators
namespace PlanarArxiv.Construction

/-- Quantitative inverse estimate for the literal transposed two-coordinate
Gram block. No derivative of the Gram entries is required. -/
theorem two_by_two_negative_scalar_l1_bound {c g : ℝ} (hc : 0 < c) (hg : g ≤ -c)
    (A : Fin 2 → Fin 2 → ℝ)
    (hA : ∀ i j, |A i j - (if i=j then g else 0)| ≤ c/4)
    (x : Fin 2 → ℝ) :
    |x 0|+|x 1| ≤ (2/c)*
      (|∑ i : Fin 2, x i*A i 0|+|∑ i : Fin 2, x i*A i 1|) := by
  let S := |x 0|+|x 1|
  have hscalar : c ≤ |g| := by
    rw [abs_of_neg (by linarith : g<0)]
    linarith
  have bound (j : Fin 2) :
      c*|x j| ≤ |∑ i : Fin 2,x i*A i j|+(c/4)*S := by
    have hdiag : (∑ i : Fin 2,x i*(if i=j then g else 0))=x j*g := by
      simp
    have hid : x j*g=(∑ i : Fin 2,x i*A i j)-
        ∑ i : Fin 2,x i*(A i j-(if i=j then g else 0)) := by
      simp only [mul_sub,Finset.sum_sub_distrib,hdiag]
      ring
    have herr : |∑ i : Fin 2,x i*(A i j-(if i=j then g else 0))| ≤ (c/4)*S := by
      calc
        _ ≤ ∑ i : Fin 2,|x i*(A i j-(if i=j then g else 0))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 2,|x i| * (c/4) := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hA i j) (abs_nonneg _)
        _ = _ := by simp only [Fin.sum_univ_two,S];ring
    calc
      c*|x j| ≤ |x j*g| := by
        rw [abs_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left hscalar (abs_nonneg _)
      _ ≤ |∑ i : Fin 2,x i*A i j|+
          |∑ i : Fin 2,x i*(A i j-(if i=j then g else 0))| := by
        rw [hid]
        exact abs_sub _ _
      _ ≤ _ := add_le_add le_rfl herr
  have h := bound 0
  have h' := bound 1
  have hsum : c*S ≤ 2*(|∑ i : Fin 2,x i*A i 0|+|∑ i : Fin 2,x i*A i 1|) := by
    dsimp only [S] at *
    linarith
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm c] using hsum)

end PlanarArxiv.Construction
