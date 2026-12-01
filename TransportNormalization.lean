import ResidualNormalization

set_option autoImplicit false

noncomputable section

namespace RadialPower.Residual

theorem normalized_perturbation_hasDerivAt
    {B E R : ℝ → ℝ} {t c dE dR p : ℝ}
    (hB : HasDerivAt B (c * B t) t) (hB0 : B t ≠ 0)
    (hE : HasDerivAt E dE t) (hR : HasDerivAt R dR t) :
    HasDerivAt (fun s => normalizedPerturbation p (B s) (E s) (R s))
      (dE + (p / B t) * (dR - c * R t)) t := by
  change HasDerivAt (fun s => E s + (p / B s) * R s)
    (dE + (p / B t) * (dR - c * R t)) t
  have h := hE.add (((hasDerivAt_const t p).div hB hB0).mul hR)
  exact h.congr_deriv (by
    simp only [Pi.div_apply]
    field_simp [hB0]
    ring)

theorem normalized_transport_bound
    {p B b₀ E rem dE drem c Cg Cr V d e : ℝ}
    (hp : 0 < p) (hb₀ : 0 < b₀) (hB : b₀ ≤ B)
    (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr) (hV : 0 ≤ V)
    (hd : 0 ≤ d) (he : 0 ≤ e)
    (hE : |E| ≤ Cg * d) (hdE : |dE| ≤ Cg * d)
    (hrem : |rem| ≤ Cr * e / p) (hdrem : |drem| ≤ Cr * e / p)
    (hc : |c| ≤ V) :
    |normalizedPerturbation p B E rem| ≤
        (Cg + (1 + V) * Cr / b₀ + 1) * (d + e) ∧
    |dE + (p / B) * (drem - c * rem)| ≤
        (Cg + (1 + V) * Cr / b₀ + 1) * (d + e) := by
  have hK : 0 ≤ (1 + V) * Cr :=
    mul_nonneg (by linarith) hCr
  have hCr_le : Cr ≤ (1 + V) * Cr := by
    nlinarith [mul_nonneg hV hCr]
  have hrem' : |rem| ≤ (1 + V) * Cr * e / p := by
    calc
      |rem| ≤ Cr * e / p := hrem
      _ ≤ (1 + V) * Cr * e / p := by
        simpa only [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCr_le he)
            (inv_nonneg.mpr hp.le)
  have htransport : |drem - c * rem| ≤ (1 + V) * Cr * e / p := by
    calc
      |drem - c * rem| ≤ |drem| + |c * rem| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          (abs_sub_le drem 0 (c * rem))
      _ = |drem| + |c| * |rem| := by rw [abs_mul]
      _ ≤ Cr * e / p + V * (Cr * e / p) :=
        add_le_add hdrem (mul_le_mul hc hrem (abs_nonneg rem) hV)
      _ = (1 + V) * Cr * e / p := by ring
  constructor
  · exact normalized_perturbation_bound
      hp hb₀ hB hCg hK hd he hE hrem'
  · change |normalizedPerturbation p B dE (drem - c * rem)| ≤
      (Cg + (1 + V) * Cr / b₀ + 1) * (d + e)
    exact normalized_perturbation_bound
      hp hb₀ hB hCg hK hd he hdE htransport

end RadialPower.Residual
