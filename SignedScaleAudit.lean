import Mathlib

set_option autoImplicit false
open Set MeasureTheory
namespace PlanarArxiv.SignedScale

/-- Both normalization equations in A.1 are invariant under reversal of
the scale's sign. This observation concerns the prefactors alone. -/
theorem prefactors_neg (δ p q A B : ℝ) :
    ((-δ)^2*q*B^p/A=1 ∧ (-δ)^2*p*A^q/B=1) ↔
      (δ^2*q*B^p/A=1 ∧ δ^2*p*A^q/B=1) := by simp only [neg_sq]

theorem negative_scale_tail_empty {δ ρ : ℝ} (hd : δ<0) (hr : 0<ρ) (R : ℝ) :
    {y : EuclideanSpace ℝ (Fin 2) | R<‖y‖ ∧ ‖y‖<ρ/δ} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  exact (not_lt_of_ge (norm_nonneg y)) (hy.2.trans (div_neg_of_pos_of_neg hr hd))

theorem tail_integral_eq_zero {δ ρ : ℝ} (hd : δ<0) (hr : 0<ρ) (R : ℝ)
    (f : EuclideanSpace ℝ (Fin 2)→ℝ) :
    (∫ y in {z | R<‖z‖ ∧ ‖z‖<ρ/δ}, f y)=0 := by
  rw [negative_scale_tail_empty hd hr R, setIntegral_empty]

/-- The ordinary real logarithm in the manuscript asks for a real t
with exp t = 1/δ. This avoids relying on mathlib's totalized Real.log. -/
theorem no_real_log_inverse {δ : ℝ} (hd : δ<0) :
    ¬ ∃ t : ℝ, Real.exp t=1/δ := by
  rintro ⟨t,ht⟩
  exact (Real.exp_pos t).not_ge (ht.trans_le (div_neg_of_pos_of_neg one_pos hd).le)

end PlanarArxiv.SignedScale
