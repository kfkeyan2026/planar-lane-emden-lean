import Mathlib
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
namespace RadialPower.Matching

theorem transport_numeric_cell_bound
    {p M F D K f g DL DS Xu Xv Yu Yv : ℝ}
    (hp : 1 ≤ p) (_hM : 0 ≤ M) (hF : 0 ≤ F) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hfB : f ≤ F/p) (hgB : g ≤ F/p)
    (hvel : |DL|+p^2*|DS| ≤ M)
    (hdil : |p*f*Xu|+|p*g*Xv| ≤ D)
    (hparam : |Yu|+|Yv| ≤ K*p) :
    |f*(DL*Xu+DS*Yu)|+|g*(DL*Xv+DS*Yv)| ≤ (M*D+F*M*K)/p := by
  have hp0 : 0 < p := by linarith
  have hpn : 0 ≤ p := le_of_lt hp0
  have hpsq : p ≤ p ^ 2 := by nlinarith
  have hDL : |DL| ≤ M := by
    have hn : 0 ≤ p ^ 2 * |DS| :=
      mul_nonneg (sq_nonneg p) (abs_nonneg DS)
    linarith
  have hDSp : |DS| * p ≤ M := by
    calc
      |DS| * p ≤ p ^ 2 * |DS| := by
        nlinarith [mul_le_mul_of_nonneg_right hpsq (abs_nonneg DS)]
      _ ≤ M := by linarith [abs_nonneg DL]
  have hFp : 0 ≤ F / p := div_nonneg hF hpn
  have hx : f * |Xu| + g * |Xv| ≤ D / p := by
    apply (le_div_iff₀ hp0).2
    have hh : p * f * |Xu| + p * g * |Xv| ≤ D := by
      simpa only [abs_mul, abs_of_nonneg hpn,
        abs_of_nonneg hf, abs_of_nonneg hg] using hdil
    nlinarith [hh]
  have hy : f * |Yu| + g * |Yv| ≤ (F / p) * (K * p) := by
    calc
      f * |Yu| + g * |Yv| ≤
          (F / p) * |Yu| + (F / p) * |Yv| :=
        add_le_add
          (mul_le_mul_of_nonneg_right hfB (abs_nonneg Yu))
          (mul_le_mul_of_nonneg_right hgB (abs_nonneg Yv))
      _ = (F / p) * (|Yu| + |Yv|) := by ring
      _ ≤ (F / p) * (K * p) :=
        mul_le_mul_of_nonneg_left hparam hFp
  have hu :
      |f * (DL * Xu + DS * Yu)| ≤
        |DL| * (f * |Xu|) + |DS| * (f * |Yu|) := by
    calc
      |f * (DL * Xu + DS * Yu)| =
          f * |DL * Xu + DS * Yu| := by
        rw [abs_mul, abs_of_nonneg hf]
      _ ≤ f * (|DL * Xu| + |DS * Yu|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hf
      _ = |DL| * (f * |Xu|) + |DS| * (f * |Yu|) := by
        simp only [abs_mul]
        ring
  have hv :
      |g * (DL * Xv + DS * Yv)| ≤
        |DL| * (g * |Xv|) + |DS| * (g * |Yv|) := by
    calc
      |g * (DL * Xv + DS * Yv)| =
          g * |DL * Xv + DS * Yv| := by
        rw [abs_mul, abs_of_nonneg hg]
      _ ≤ g * (|DL * Xv| + |DS * Yv|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hg
      _ = |DL| * (g * |Xv|) + |DS| * (g * |Yv|) := by
        simp only [abs_mul]
        ring
  calc
    |f * (DL * Xu + DS * Yu)| + |g * (DL * Xv + DS * Yv)| ≤
        (|DL| * (f * |Xu|) + |DS| * (f * |Yu|)) +
        (|DL| * (g * |Xv|) + |DS| * (g * |Yv|)) :=
      add_le_add hu hv
    _ = |DL| * (f * |Xu| + g * |Xv|) +
        |DS| * (f * |Yu| + g * |Yv|) := by ring
    _ ≤ |DL| * (D / p) + |DS| * ((F / p) * (K * p)) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hx (abs_nonneg DL))
        (mul_le_mul_of_nonneg_left hy (abs_nonneg DS))
    _ = |DL| * (D / p) + ((F / p) * K) * (|DS| * p) := by ring
    _ ≤ M * (D / p) + ((F / p) * K) * M :=
      add_le_add
        (mul_le_mul_of_nonneg_right hDL (div_nonneg hD hpn))
        (mul_le_mul_of_nonneg_left hDSp (mul_nonneg hFp hK))
    _ = (M * D + F * M * K) / p := by ring

theorem transport_numeric_profile_bound
    {p M A K DL DS Xu Xv Yu Yv : ℝ}
    (hp : 1 ≤ p) (_hM : 0 ≤ M) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hvel : |DL|+p^2*|DS| ≤ M)
    (hrad : |Xu|+|Xv| ≤ A) (hparam : |Yu|+|Yv| ≤ K*p) :
    |DL*Xu+DS*Yu|+|DL*Xv+DS*Yv| ≤ M*(A+K) := by
  have hpsq : p ≤ p ^ 2 := by nlinarith
  have hDL : |DL| ≤ M := by
    have hn : 0 ≤ p ^ 2 * |DS| :=
      mul_nonneg (sq_nonneg p) (abs_nonneg DS)
    linarith
  have hDSp : |DS| * p ≤ M := by
    calc
      |DS| * p ≤ p ^ 2 * |DS| := by
        nlinarith [mul_le_mul_of_nonneg_right hpsq (abs_nonneg DS)]
      _ ≤ M := by linarith [abs_nonneg DL]
  calc
    |DL * Xu + DS * Yu| + |DL * Xv + DS * Yv| ≤
        (|DL * Xu| + |DS * Yu|) + (|DL * Xv| + |DS * Yv|) :=
      add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ = |DL| * (|Xu| + |Xv|) + |DS| * (|Yu| + |Yv|) := by
      simp only [abs_mul]
      ring
    _ ≤ |DL| * A + |DS| * (K * p) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hrad (abs_nonneg DL))
        (mul_le_mul_of_nonneg_left hparam (abs_nonneg DS))
    _ = |DL| * A + K * (|DS| * p) := by ring
    _ ≤ M * A + K * M :=
      add_le_add
        (mul_le_mul_of_nonneg_right hDL hA)
        (mul_le_mul_of_nonneg_left hDSp hK)
    _ = M * (A + K) := by ring

end RadialPower.Matching
