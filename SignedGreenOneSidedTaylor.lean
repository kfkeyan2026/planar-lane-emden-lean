import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Filter
open scoped Topology

namespace RadialPower.SignedGreen

private theorem remainder_bound
    (g g1 g2 : ℝ → ℝ) {L s D : ℝ}
    (hs : 0 ≤ s) (hsL : s ≤ L) (hD : 0 ≤ D)
    (hD1 : ∀ x ∈ Icc (0 : ℝ) L,
      HasDerivWithinAt g (g1 x) (Icc 0 L) x)
    (hD2 : ∀ x ∈ Icc (0 : ℝ) L,
      HasDerivWithinAt g1 (g2 x) (Icc 0 L) x)
    (hbound : ∀ x ∈ Icc (0 : ℝ) L, |g2 x - g2 0| ≤ D) :
    |g s - g 0 - g1 0 * s - (g2 0 / 2) * s ^ 2| ≤ D * s ^ 2 := by
  have hsub : Icc (0 : ℝ) s ⊆ Icc (0 : ℝ) L := by
    intro x hx
    exact ⟨hx.1, hx.2.trans hsL⟩
  let u : ℝ → ℝ := fun x => g1 x - g1 0 - g2 0 * x
  have hu : ∀ x ∈ Icc (0 : ℝ) s,
      HasDerivWithinAt u (g2 x - g2 0) (Icc 0 s) x := by
    intro x hx
    have hh :=
      (((hD2 x (hsub hx)).mono hsub).sub
        ((hasDerivAt_const x (g1 0)).hasDerivWithinAt)).sub
        (((hasDerivAt_id x).const_mul (g2 0)).hasDerivWithinAt)
    dsimp [u]
    convert hh using 1 <;> first | rfl | ring
  have hub : ∀ x ∈ Icc (0 : ℝ) s, |u x| ≤ D * x := by
    intro x hx
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      hu
      (fun y hy => by
        rw [Real.norm_eq_abs]
        exact hbound y (hsub ⟨hy.1, le_of_lt hy.2⟩))
      x hx
    simpa [u, Real.norm_eq_abs] using h
  let r : ℝ → ℝ :=
    fun x => g x - g 0 - g1 0 * x - (g2 0 / 2) * x ^ 2
  have hr : ∀ x ∈ Icc (0 : ℝ) s,
      HasDerivWithinAt r (u x) (Icc 0 s) x := by
    intro x hx
    have hh :=
      ((((hD1 x (hsub hx)).mono hsub).sub
        ((hasDerivAt_const x (g 0)).hasDerivWithinAt)).sub
        (((hasDerivAt_id x).const_mul (g1 0)).hasDerivWithinAt)).sub
        ((((hasDerivAt_id x).pow 2).const_mul (g2 0 / 2)).hasDerivWithinAt)
    simp only [id_eq, sub_zero, mul_one, Nat.reduceSub, pow_one] at hh
    have hscalar :
        g1 x - g1 0 - (g2 0 / 2) * ((↑(2 : ℕ) : ℝ) * x) =
          g1 x - g1 0 - g2 0 * x := by
      ring
    rw [hscalar] at hh
    dsimp [r, u]
    convert hh using 1 <;> rfl
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    hr
    (fun x hx => by
      rw [Real.norm_eq_abs]
      exact (hub x ⟨hx.1, le_of_lt hx.2⟩).trans
        (mul_le_mul_of_nonneg_left (le_of_lt hx.2) hD))
    s ⟨hs, le_rfl⟩
  simpa [r, Real.norm_eq_abs, pow_two, mul_assoc] using h

theorem one_sided_holder_derivative_bound
    (g g1 g2 : ℝ → ℝ) {t S H β : ℝ}
    (ht : 0 < t) (_hS : 0 ≤ S) (hH : 0 ≤ H) (hβ : 0 ≤ β)
    (hD1 : ∀ x ∈ Icc (0 : ℝ) (2*t), HasDerivWithinAt g (g1 x) (Icc 0 (2*t)) x)
    (hD2 : ∀ x ∈ Icc (0 : ℝ) (2*t), HasDerivWithinAt g1 (g2 x) (Icc 0 (2*t)) x)
    (hval : ∀ x ∈ Icc (0 : ℝ) (2*t), |g x| ≤ S)
    (hholder : ∀ x ∈ Icc (0 : ℝ) (2*t), |g2 x-g2 0| ≤ H*x^β) :
    |g1 0| ≤ 4*S/t + 4*H*(2*t)^β*t := by
  let D : ℝ := H * (2 * t) ^ β
  have hD : 0 ≤ D :=
    mul_nonneg hH (Real.rpow_nonneg (by positivity) β)
  have hb : ∀ x ∈ Icc (0 : ℝ) (2 * t), |g2 x - g2 0| ≤ D := by
    intro x hx
    exact (hholder x hx).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hx.1 hx.2 hβ) hH)
  have ht2 : 0 ≤ 2 * t := by positivity
  have htmem : t ∈ Icc (0 : ℝ) (2 * t) := by
    constructor <;> linarith
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * t) :=
    ⟨le_rfl, ht2⟩
  have h2mem : 2 * t ∈ Icc (0 : ℝ) (2 * t) :=
    ⟨ht2, le_rfl⟩
  have hr1 := remainder_bound g g1 g2 (le_of_lt ht) htmem.2 hD hD1 hD2 hb
  have hr2 := remainder_bound g g1 g2 ht2 le_rfl hD hD1 hD2 hb
  have hv0 := abs_le.mp (hval 0 h0mem)
  have hv1 := abs_le.mp (hval t htmem)
  have hv2 := abs_le.mp (hval (2 * t) h2mem)
  have he1 := abs_le.mp hr1
  have he2 := abs_le.mp hr2
  have hlinear : |2 * t * g1 0| ≤ 8 * S + 8 * D * t ^ 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [he1.1, he1.2, he2.1, he2.2,
      hv0.1, hv0.2, hv1.1, hv1.2, hv2.1, hv2.2]
  have habs : |2 * t * g1 0| = 2 * t * |g1 0| := by
    rw [abs_mul, abs_of_nonneg ht2]
  rw [habs] at hlinear
  have hdiv : (4 * S / t) * t = 4 * S := by
    exact div_mul_cancel₀ (4 * S) (ne_of_gt ht)
  have hresult : |g1 0| ≤ 4 * S / t + 4 * D * t := by
    nlinarith
  simpa [D, mul_assoc] using hresult

end RadialPower.SignedGreen
