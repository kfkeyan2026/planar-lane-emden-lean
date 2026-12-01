import ProjectionRadialTailDerivatives

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open Set Filter
open scoped Topology

noncomputable section

namespace RadialPower.ProjectionTail

/-- The actual fourth derivative, obtained by differentiating the third
derivative identity on an open neighborhood of the positive radius. -/
theorem radial_fourth_tail_identity {u f : ℝ → ℝ} {M r : ℝ}
    (hr : 0 < r)
    (hode : ∀ t : ℝ, 0 < t →
      HasDerivAt (deriv u) (-f t - deriv u t / t) t)
    (hf : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ f t)
    (hdf : DifferentiableAt ℝ (deriv f) r) :
    deriv (deriv (deriv (deriv u))) r - 6 * M / r ^ 4 =
      -deriv (deriv f) r + deriv f r / r - 3 * f r / r ^ 2 -
        6 * (deriv u r + M / r) / r ^ 3 := by
  have hgerm :
      deriv (deriv (deriv u)) =ᶠ[𝓝 r]
        (fun t : ℝ => -deriv f t + f t / t + 2 * deriv u t / t ^ 2) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    simpa using
      (radial_second_third_tail_identities (M := 0) ht hode (hf t ht)).2
  have hRHS :=
    (hdf.hasDerivAt.neg.add
      ((hf r hr).hasDerivAt.div (hasDerivAt_id r) hr.ne')).add
      (((hode r hr).const_mul 2).div
        ((hasDerivAt_id r).pow 2) (pow_ne_zero 2 hr.ne'))
  have hfourth := hRHS.congr_of_eventuallyEq hgerm
  simp only [Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, mul_one] at hfourth
  rw [hfourth.deriv]
  field_simp [hr.ne']
  ring

/-- Quantitative fourth radial derivative error.

This helper still requires an actual source-second derivative bound at
the later application; it is not a proof of the full original lemma. -/
theorem radial_fourth_tail_bound {u f : ℝ → ℝ}
    {M r m C D E F : ℝ}
    (hr : 0 < r)
    (hode : ∀ t : ℝ, 0 < t →
      HasDerivAt (deriv u) (-f t - deriv u t / t) t)
    (hf : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ f t)
    (hdf : DifferentiableAt ℝ (deriv f) r)
    (hfirst : |deriv u r + M / r| ≤ C * r ^ (1 - m))
    (hsource : |f r| ≤ D * r ^ (-m))
    (hsourceDeriv : |deriv f r| ≤ E * r ^ (-m - 1))
    (hsourceSecond : |deriv (deriv f) r| ≤ F * r ^ (-m - 2)) :
    |deriv (deriv (deriv (deriv u))) r - 6 * M / r ^ 4| ≤
      (F + E + 3 * D + 6 * C) * r ^ (-m - 2) := by
  have hid := radial_fourth_tail_identity (M := M) hr hode hf hdf
  have hAbs (A B : ℝ) : |A - B| ≤ |A| + |B| := by
    calc
      |A - B| = |A + (-B)| := congrArg abs (sub_eq_add_neg A B)
      _ ≤ |A| + |(-B)| := abs_add_le A (-B)
      _ = |A| + |B| := by rw [abs_neg]
  have hratio₁ : r ^ (-m - 1) / r = r ^ (-m - 2) := by
    rw [← Real.rpow_sub_one hr.ne']
    congr 1
    ring
  have hratio₂ : r ^ (-m) / r ^ 2 = r ^ (-m - 2) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_sub hr]
    norm_num
  have hratio₃ : r ^ (1 - m) / r ^ 3 = r ^ (-m - 2) := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_sub hr]
    congr 1
    ring
  have hdfBound : |deriv f r / r| ≤ E * r ^ (-m - 2) := by
    calc
      |deriv f r / r| = |deriv f r| / r := by
        rw [abs_div, abs_of_pos hr]
      _ ≤ E * r ^ (-m - 1) / r :=
        div_le_div_of_nonneg_right hsourceDeriv (le_of_lt hr)
      _ = E * r ^ (-m - 2) := by
        rw [mul_div_assoc, hratio₁]
  have hfRatio : |f r| / r ^ 2 ≤ D * r ^ (-m - 2) := by
    calc
      |f r| / r ^ 2 ≤ D * r ^ (-m) / r ^ 2 :=
        div_le_div_of_nonneg_right hsource
          (le_of_lt (pow_pos hr 2))
      _ = D * r ^ (-m - 2) := by
        rw [mul_div_assoc, hratio₂]
  have hfBound : |3 * f r / r ^ 2| ≤ 3 * D * r ^ (-m - 2) := by
    calc
      |3 * f r / r ^ 2| = 3 * (|f r| / r ^ 2) := by
        rw [abs_div, abs_mul, abs_of_pos (pow_pos hr 2)]
        norm_num
        ring
      _ ≤ 3 * (D * r ^ (-m - 2)) :=
        mul_le_mul_of_nonneg_left hfRatio (by norm_num)
      _ = 3 * D * r ^ (-m - 2) := by ring
  have huRatio :
      |deriv u r + M / r| / r ^ 3 ≤ C * r ^ (-m - 2) := by
    calc
      |deriv u r + M / r| / r ^ 3 ≤ C * r ^ (1 - m) / r ^ 3 :=
        div_le_div_of_nonneg_right hfirst
          (le_of_lt (pow_pos hr 3))
      _ = C * r ^ (-m - 2) := by
        rw [mul_div_assoc, hratio₃]
  have huBound :
      |6 * (deriv u r + M / r) / r ^ 3| ≤
        6 * C * r ^ (-m - 2) := by
    calc
      |6 * (deriv u r + M / r) / r ^ 3| =
          6 * (|deriv u r + M / r| / r ^ 3) := by
        rw [abs_div, abs_mul, abs_of_pos (pow_pos hr 3)]
        norm_num
        ring
      _ ≤ 6 * (C * r ^ (-m - 2)) :=
        mul_le_mul_of_nonneg_left huRatio (by norm_num)
      _ = 6 * C * r ^ (-m - 2) := by ring
  rw [hid]
  calc
    |-deriv (deriv f) r + deriv f r / r - 3 * f r / r ^ 2 -
        6 * (deriv u r + M / r) / r ^ 3| ≤
        |(-deriv (deriv f) r + deriv f r / r) - 3 * f r / r ^ 2| +
          |6 * (deriv u r + M / r) / r ^ 3| :=
      hAbs
        ((-deriv (deriv f) r + deriv f r / r) - 3 * f r / r ^ 2)
        (6 * (deriv u r + M / r) / r ^ 3)
    _ ≤ (|-deriv (deriv f) r + deriv f r / r| +
          |3 * f r / r ^ 2|) +
          |6 * (deriv u r + M / r) / r ^ 3| :=
      add_le_add
        (hAbs (-deriv (deriv f) r + deriv f r / r)
          (3 * f r / r ^ 2))
        le_rfl
    _ ≤ ((|-deriv (deriv f) r| + |deriv f r / r|) +
          |3 * f r / r ^ 2|) +
          |6 * (deriv u r + M / r) / r ^ 3| :=
      add_le_add
        (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ = ((|deriv (deriv f) r| + |deriv f r / r|) +
          |3 * f r / r ^ 2|) +
          |6 * (deriv u r + M / r) / r ^ 3| := by
      rw [abs_neg]
    _ ≤ ((F * r ^ (-m - 2) + E * r ^ (-m - 2)) +
          3 * D * r ^ (-m - 2)) +
          6 * C * r ^ (-m - 2) :=
      add_le_add
        (add_le_add (add_le_add hsourceSecond hdfBound) hfBound)
        huBound
    _ = (F + E + 3 * D + 6 * C) * r ^ (-m - 2) := by ring

end RadialPower.ProjectionTail

#print axioms RadialPower.ProjectionTail.radial_fourth_tail_identity
#print axioms RadialPower.ProjectionTail.radial_fourth_tail_bound
