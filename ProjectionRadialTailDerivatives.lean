import FiniteTailQuantitative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open Set Filter
open scoped Topology

noncomputable section

namespace RadialPower.ProjectionTail

/-- Actual second and third derivatives of a radial solution of
u''=-f-u'/r; the third derivative is derived through an open germ. -/
theorem radial_second_third_tail_identities {u f : ℝ → ℝ} {M r : ℝ}
    (hr : 0 < r)
    (hode : ∀ t : ℝ, 0 < t → HasDerivAt (deriv u) (-f t-deriv u t/t) t)
    (hf : DifferentiableAt ℝ f r) :
    deriv (deriv u) r-M/r^2 = -f r-(deriv u r+M/r)/r ∧
    deriv (deriv (deriv u)) r+2*M/r^3 =
      -deriv f r+f r/r+2*(deriv u r+M/r)/r^2 := by
  have hsecond := (hode r hr).deriv
  have hgerm :
      deriv (deriv u) =ᶠ[𝓝 r] (fun t : ℝ => -f t - deriv u t / t) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (hode t ht).deriv
  have hRHS :=
    hf.hasDerivAt.neg.sub
      ((hode r hr).div (hasDerivAt_id r) hr.ne')
  have hthird :
      HasDerivAt (deriv (deriv u))
        (-deriv f r -
          ((-f r - deriv u r / r) * r - deriv u r) / r ^ 2) r := by
    simpa only [id_eq, mul_one, one_mul, pow_two] using
      hRHS.congr_of_eventuallyEq hgerm
  constructor
  · rw [hsecond]
    field_simp [hr.ne']
    ring
  · rw [hthird.deriv]
    field_simp [hr.ne']
    ring

/-- Quantitative actual second and third radial derivative errors.
Only the ODE and the already established first remainder/source bounds
are inputs. The source derivative bound will come from power jets. -/
theorem radial_second_third_tail_bounds {u f : ℝ → ℝ} {M r m C D E : ℝ}
    (hr : 0 < r)
    (hode : ∀ t : ℝ, 0 < t → HasDerivAt (deriv u) (-f t-deriv u t/t) t)
    (hf : DifferentiableAt ℝ f r)
    (hfirst : |deriv u r+M/r| ≤ C*r^(1-m))
    (hsource : |f r| ≤ D*r^(-m))
    (hsourceDeriv : |deriv f r| ≤ E*r^(-m-1)) :
    |deriv (deriv u) r-M/r^2| ≤ (D+C)*r^(-m) ∧
    |deriv (deriv (deriv u)) r+2*M/r^3| ≤ (E+D+2*C)*r^(-m-1) := by
  have hid := radial_second_third_tail_identities (M := M) hr hode hf
  have hratio₁ : r ^ (1 - m) / r = r ^ (-m) := by
    rw [← Real.rpow_sub_one hr.ne']
    congr 1
    ring
  have hratio₂ : r ^ (1 - m) / r ^ 2 = r ^ (-m - 1) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_sub hr]
    congr 1
    ring
  have hratio₃ : r ^ (-m) / r = r ^ (-m - 1) := by
    rw [Real.rpow_sub_one hr.ne']
  have hfirst₁ :
      |deriv u r + M / r| / r ≤ C * r ^ (-m) := by
    calc
      |deriv u r + M / r| / r ≤ C * r ^ (1 - m) / r :=
        div_le_div_of_nonneg_right hfirst (le_of_lt hr)
      _ = C * r ^ (-m) := by rw [mul_div_assoc, hratio₁]
  have hfirst₂ :
      |deriv u r + M / r| / r ^ 2 ≤ C * r ^ (-m - 1) := by
    calc
      |deriv u r + M / r| / r ^ 2 ≤ C * r ^ (1 - m) / r ^ 2 :=
        div_le_div_of_nonneg_right hfirst (le_of_lt (sq_pos_of_pos hr))
      _ = C * r ^ (-m - 1) := by rw [mul_div_assoc, hratio₂]
  have hsource₁ : |f r / r| ≤ D * r ^ (-m - 1) := by
    calc
      |f r / r| = |f r| / r := by rw [abs_div, abs_of_pos hr]
      _ ≤ D * r ^ (-m) / r :=
        div_le_div_of_nonneg_right hsource (le_of_lt hr)
      _ = D * r ^ (-m - 1) := by rw [mul_div_assoc, hratio₃]
  have hfirst₃ :
      |2 * (deriv u r + M / r) / r ^ 2| ≤
        2 * C * r ^ (-m - 1) := by
    calc
      |2 * (deriv u r + M / r) / r ^ 2| =
          2 * (|deriv u r + M / r| / r ^ 2) := by
        rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hr)]
        norm_num
        ring
      _ ≤ 2 * (C * r ^ (-m - 1)) :=
        mul_le_mul_of_nonneg_left hfirst₂ (by norm_num)
      _ = 2 * C * r ^ (-m - 1) := by ring
  constructor
  · rw [hid.1]
    calc
      |-f r - (deriv u r + M / r) / r| ≤
          |-f r| + |(deriv u r + M / r) / r| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          (abs_sub_le (-f r) 0 ((deriv u r + M / r) / r))
      _ = |f r| + |deriv u r + M / r| / r := by
        rw [abs_neg, abs_div, abs_of_pos hr]
      _ ≤ D * r ^ (-m) + C * r ^ (-m) :=
        add_le_add hsource hfirst₁
      _ = (D + C) * r ^ (-m) := by ring
  · rw [hid.2]
    calc
      |-deriv f r + f r / r + 2 * (deriv u r + M / r) / r ^ 2| ≤
          |-deriv f r + f r / r| +
            |2 * (deriv u r + M / r) / r ^ 2| :=
        abs_add_le _ _
      _ ≤ (|-deriv f r| + |f r / r|) +
            |2 * (deriv u r + M / r) / r ^ 2| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ = (|deriv f r| + |f r / r|) +
            |2 * (deriv u r + M / r) / r ^ 2| := by rw [abs_neg]
      _ ≤ (E * r ^ (-m - 1) + D * r ^ (-m - 1)) +
            2 * C * r ^ (-m - 1) :=
        add_le_add (add_le_add hsourceDeriv hsource₁) hfirst₃
      _ = (E + D + 2 * C) * r ^ (-m - 1) := by ring

end RadialPower.ProjectionTail

#print axioms RadialPower.ProjectionTail.radial_second_third_tail_identities
#print axioms RadialPower.ProjectionTail.radial_second_third_tail_bounds
