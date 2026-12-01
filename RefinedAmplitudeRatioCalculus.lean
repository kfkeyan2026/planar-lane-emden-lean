import RefinedExpC1Remainder
import MatchingCoefficientJets

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
namespace RadialPower.Matching.C1Algebra
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Exact exponentiation preserves the second-order error in a small
amplitude ratio, for the true first Frechet jet. -/
theorem exp_refined_ratio_boundAt {d h : X → ℝ} {x : X}
    {p c c₀ A B C D : ℝ}
    (hp : 0 < p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hc : 0 ≤ c) (hcB : c ≤ B/p) (hc₀ : |c-c₀| ≤ B/p^2)
    (hlarge : B*D ≤ p)
    (hd : BoundAt d x D) (hh : BoundAt h x A)
    (he : BoundAt (fun y => d y-h y) x (C/p)) :
    BoundAt (fun y => Real.exp (c*d y)-1-c₀*h y) x
      ((2*(B*D)^2+B*C+B*A)/p^2) := by
  have harg : BoundAt (fun y => c*d y) x (B*D/p) := by
    apply (boundAt_const_mul c hd).mono
    rw [abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_right hcB hD).trans_eq (by ring)
  have ht := exp_first_order_remainder_boundAt (mul_nonneg hB hD) hp hlarge harg
  have hfirst : BoundAt (fun y => c*(d y-h y)) x (B*C/p^2) := by
    apply (boundAt_const_mul c he).mono
    rw [abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_right hcB (div_nonneg hC hp.le)).trans_eq (by ring)
  have hsecond : BoundAt (fun y => (c-c₀)*h y) x (B*A/p^2) := by
    apply (boundAt_const_mul (c-c₀) hh).mono
    exact (mul_le_mul_of_nonneg_right hc₀ hA).trans_eq (by ring)
  have hsum := boundAt_add (boundAt_add ht hfirst) hsecond
  have hid : (fun y => (Real.exp (c*d y)-1-c*d y+c*(d y-h y))+(c-c₀)*h y) =
      (fun y => Real.exp (c*d y)-1-c₀*h y) := by
    funext y; ring
  rw [hid] at hsum
  convert hsum using 1
  ring

/-- Reinstating the finite mass ratio retains the second-order error. -/
theorem product_refined_ratio_boundAt {a b h : X → ℝ} {x : X}
    {p A B C : ℝ}
    (ha : BoundAt a x A)
    (hb : BoundAt (fun y => b y-1) x (B/p^2))
    (he : BoundAt (fun y => a y-1-h y) x (C/p^2)) :
    BoundAt (fun y => a y*b y-1-h y) x ((C+2*A*B)/p^2) := by
  have hh := boundAt_add he (boundAt_mul ha hb)
  have hid : (fun y => a y-1-h y+a y*(b y-1)) =
      (fun y => a y*b y-1-h y) := by funext y; ring
  rw [hid] at hh
  convert hh using 1
  ring

theorem exp_boundAt_of_small {f : X → ℝ} {x : X}
    (hf : BoundAt f x 1) : BoundAt (fun y => Real.exp (f y)) x (Real.exp 1) := by
  have he : Real.exp (f x) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans hf.2.1)
  have hh := hf.1.hasFDerivAt.exp
  refine ⟨hh.differentiableAt,?_,?_⟩
  · rw [abs_of_pos (Real.exp_pos _)]
    exact he
  · rw [hh.fderiv,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul he hf.2.2 (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_one _)

end RadialPower.Matching.C1Algebra
