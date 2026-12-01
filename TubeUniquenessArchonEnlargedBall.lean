import Mathlib

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace RadialPower.TubeUniqueness.Archon

theorem enlarged_ball_fixed_point_unique
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : E →L[ℝ] E) (N : E → E) (r w v : E)
    (A p R eps : ℝ)
    (hA : 0 ≤ A) (_hR : 0 ≤ R) (_heps : 0 ≤ eps)
    (hw_ball : ‖w‖ ≤ R * eps)
    (hv_ball : ‖v‖ ≤ R * eps)
    (hw : w = K (r + N w))
    (hv : v = K (r + N v))
    (hquadratic :
      ‖N w - N v‖ ≤ A * p^2 * (‖w‖ + ‖v‖) * ‖w - v‖)
    (hcontraction : 2 * ‖K‖ * A * p^2 * R * eps < 1) :
    w = v := by
  have hdiff : w - v = K (N w - N v) := by
    calc
      w - v = K (r + N w) - K (r + N v) :=
        congrArg₂ (fun a b : E => a - b) hw hv
      _ = K ((r + N w) - (r + N v)) :=
        (K.map_sub (r + N w) (r + N v)).symm
      _ = K (N w - N v) := by
        congr 1
        abel
  have hq : 0 ≤ ‖K‖ * A * p^2 :=
    mul_nonneg (mul_nonneg (norm_nonneg K) hA) (sq_nonneg p)
  have hsum : ‖w‖ + ‖v‖ ≤ 2 * R * eps := by
    linarith
  have hbound :
      ‖w - v‖ ≤ (2 * ‖K‖ * A * p^2 * R * eps) * ‖w - v‖ := by
    calc
      ‖w - v‖ = ‖K (N w - N v)‖ := congrArg norm hdiff
      _ ≤ ‖K‖ * ‖N w - N v‖ := K.le_opNorm _
      _ ≤ ‖K‖ * (A * p^2 * (‖w‖ + ‖v‖) * ‖w - v‖) :=
        mul_le_mul_of_nonneg_left hquadratic (norm_nonneg K)
      _ = (‖K‖ * A * p^2) * (‖w‖ + ‖v‖) * ‖w - v‖ := by
        ring
      _ ≤ (‖K‖ * A * p^2) * (2 * R * eps) * ‖w - v‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum hq) (norm_nonneg (w - v))
      _ = (2 * ‖K‖ * A * p^2 * R * eps) * ‖w - v‖ := by
        ring
  have hzero : ‖w - v‖ = 0 := by
    nlinarith [norm_nonneg (w - v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

theorem polynomial_ball_bootstrap
    (x eps C2 C3 C1 c p : ℝ)
    (hx : 0 ≤ x) (_heps : 0 ≤ eps)
    (_hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (_hC1 : 0 ≤ C1) (_hc : 0 ≤ c)
    (hp : 0 < p)
    (hball : x ≤ C1 * c / p^2)
    (hsmall : C3 * C1 * c ≤ 1 / 2)
    (hestimate : x ≤ C2 * eps + C3 * p^2 * x^2) :
    x ≤ 2 * C2 * eps := by
  have hp2 : 0 < p^2 := by
    positivity
  have hxmul : x * p^2 ≤ C1 * c :=
    (le_div_iff₀ hp2).mp hball
  have hcoefficient : C3 * p^2 * x ≤ 1 / 2 := by
    calc
      C3 * p^2 * x = C3 * (x * p^2) := by ring
      _ ≤ C3 * (C1 * c) :=
        mul_le_mul_of_nonneg_left hxmul hC3
      _ ≤ 1 / 2 := by
        simpa only [mul_assoc] using hsmall
  have hquadratic : C3 * p^2 * x^2 ≤ (1 / 2) * x := by
    calc
      C3 * p^2 * x^2 = (C3 * p^2 * x) * x := by ring
      _ ≤ (1 / 2) * x :=
        mul_le_mul_of_nonneg_right hcoefficient hx
  nlinarith

end RadialPower.TubeUniqueness.Archon
