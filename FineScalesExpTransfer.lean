import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace RadialPower.FineScales

theorem exp_log_first_order_transfer {A a b t E : ℝ}
    (hA : 0 < A) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hsmall : |Real.log A - a| ≤ t)
    (hrem : |Real.log A - a - b| ≤ E) :
    |A - Real.exp a * (1 + b)| ≤ Real.exp a * (t ^ 2 + E) := by
  let x : ℝ := Real.log A - a
  have hxt : |x| ≤ t := hsmall
  have hx1 : |x| ≤ 1 := hxt.trans ht1
  have htaylor : |Real.exp x - 1 - x| ≤ x ^ 2 :=
    Real.abs_exp_sub_one_sub_id_le hx1
  have hxsq : x ^ 2 ≤ t ^ 2 := by
    have hmul : |x| * |x| ≤ t * t :=
      mul_le_mul hxt hxt (abs_nonneg x) ht
    simpa only [← pow_two, sq_abs] using hmul
  have hxb : |x - b| ≤ E := hrem
  have htransfer : |Real.exp x - 1 - b| ≤ t ^ 2 + E := by
    calc
      |Real.exp x - 1 - b| =
          |(Real.exp x - 1 - x) + (x - b)| := by
            congr 1
            ring
      _ ≤ |Real.exp x - 1 - x| + |x - b| :=
        abs_add_le _ _
      _ ≤ x ^ 2 + E := add_le_add htaylor hxb
      _ ≤ t ^ 2 + E := add_le_add hxsq le_rfl
  have hax : a + x = Real.log A := by
    dsimp [x]
    ring
  have hAeq : A = Real.exp a * Real.exp x := by
    calc
      A = Real.exp (Real.log A) := (Real.exp_log hA).symm
      _ = Real.exp (a + x) := by rw [hax]
      _ = Real.exp a * Real.exp x := Real.exp_add a x
  have hfactor :
      A - Real.exp a * (1 + b) =
        Real.exp a * (Real.exp x - 1 - b) := by
    rw [hAeq]
    ring
  rw [hfactor, abs_mul, abs_of_pos (Real.exp_pos a)]
  exact mul_le_mul_of_nonneg_left htransfer (Real.exp_pos a).le

end RadialPower.FineScales
