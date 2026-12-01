import MatchingC1Algebra

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

namespace RadialPower.Matching.C1Algebra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem exp_first_order_remainder_boundAt {f : X → ℝ} {x : X} {A p : ℝ}
    (hA : 0 ≤ A) (hp : 0 < p) (hAp : A ≤ p)
    (hf : BoundAt f x (A / p)) :
    BoundAt (fun y => Real.exp (f y) - 1 - f y) x (2 * A ^ 2 / p ^ 2) := by
  have hr : 0 ≤ A / p := div_nonneg hA hp.le
  have hr_one : A / p ≤ 1 := (div_le_one hp).2 hAp
  have hx : |f x| ≤ 1 := hf.2.1.trans hr_one
  have hsquare : (f x) ^ 2 ≤ (A / p) ^ 2 := by
    have hm := mul_le_mul hf.2.1 hf.2.1 (abs_nonneg (f x)) hr
    nlinarith [sq_abs (f x)]
  have hscale : 2 * (A / p) ^ 2 = 2 * A ^ 2 / p ^ 2 := by
    rw [div_pow]
    ring
  have hder :
      HasFDerivAt (fun y => Real.exp (f y) - 1 - f y)
        ((Real.exp (f x) - 1) • fderiv ℝ f x) x := by
    convert! ((hf.1.hasFDerivAt.exp.sub_const 1).sub hf.1.hasFDerivAt) using 1
    ext y
    simp [sub_smul]
  refine ⟨hder.differentiableAt, ?_, ?_⟩
  · calc
      |Real.exp (f x) - 1 - f x| ≤ (f x) ^ 2 :=
        Real.abs_exp_sub_one_sub_id_le hx
      _ ≤ (A / p) ^ 2 := hsquare
      _ ≤ 2 * (A / p) ^ 2 := by nlinarith [sq_nonneg (A / p)]
      _ = 2 * A ^ 2 / p ^ 2 := hscale
  · rw [hder.fderiv]
    have he : |Real.exp (f x) - 1| ≤ 2 * (A / p) :=
      (Real.abs_exp_sub_one_le hx).trans
        (mul_le_mul_of_nonneg_left hf.2.1 (by norm_num))
    calc
      ‖(Real.exp (f x) - 1) • fderiv ℝ f x‖ =
          |Real.exp (f x) - 1| * ‖fderiv ℝ f x‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ (2 * (A / p)) * (A / p) :=
        mul_le_mul he hf.2.2 (norm_nonneg _)
          (mul_nonneg (by norm_num) hr)
      _ = 2 * (A / p) ^ 2 := by ring
      _ = 2 * A ^ 2 / p ^ 2 := hscale

end RadialPower.Matching.C1Algebra
