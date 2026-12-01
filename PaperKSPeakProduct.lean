import PaperKSPeakLogBounds

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace PlanarArxiv.KSPeakAlgebra

/-- The two actual power ratios cancel exactly; only the harmless
additive regular-part constants remain. -/
theorem cross_ratio_product {D p q M N : ℝ} (hM : 0<M) (hN : 0<N) :
    ((M+D)*M^q/N^(p+1))*((N+D)*N^p/M^(q+1))=
      (M+D)*(N+D)/(M*N) := by
  rw [Real.rpow_add hM,Real.rpow_add hN,Real.rpow_one,Real.rpow_one]
  field_simp [hM.ne',hN.ne',(Real.rpow_pos_of_pos hM q).ne',(Real.rpow_pos_of_pos hN p).ne']

/-- Multiplying the two Green logarithm bounds controls the product of
logarithmic peaks independently of either exponent. -/
theorem log_peak_product_bound {c D p q M N : ℝ}
    (hc : 0<c) (hD : 0 ≤ D) (hp : 0<p) (hq : 0<q)
    (hM : 0<M) (hN : 0<N) (hDM : D ≤ M) (hDN : D ≤ N)
    (_hx : 0 ≤ Real.log M) (hy : 0 ≤ Real.log N)
    (hA : (c/p)*(q/4*Real.log M) ≤ (M+D)*M^q/N^(p+1))
    (hB : (c/q)*(p/4*Real.log N) ≤ (N+D)*N^p/M^(q+1)) :
    Real.log M*Real.log N ≤ 64/c^2 := by
  have hAz : 0 ≤ (M+D)*M^q/N^(p+1) := by positivity
  have hBz : 0 ≤ (c/q)*(p/4*Real.log N) := by positivity
  have hmul := mul_le_mul hA hB hBz hAz
  have hleft : ((c/p)*(q/4*Real.log M))*((c/q)*(p/4*Real.log N))=
      (c^2/16)*(Real.log M*Real.log N) := by
    field_simp [hp.ne',hq.ne']
    ring
  rw [hleft,cross_ratio_product hM hN] at hmul
  have hupper : (M+D)*(N+D)/(M*N) ≤ 4 := by
    apply (div_le_iff₀ (mul_pos hM hN)).mpr
    have hh := mul_le_mul (show M+D ≤ 2*M by linarith)
      (show N+D ≤ 2*N by linarith) (by positivity : 0 ≤ N+D)
      (by positivity : 0 ≤ 2*M)
    nlinarith only [hh]
  apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
  nlinarith only [hmul.trans hupper]

theorem factors_le_of_one_le_of_product {x y R : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hxy : x*y ≤ R) : x ≤ R ∧ y ≤ R := by
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  have hy0 : 0 ≤ y := le_trans (by norm_num) hy
  constructor
  · exact (show x ≤ x*y by nlinarith only [mul_le_mul_of_nonneg_left hy hx0]).trans hxy
  · exact (show y ≤ x*y by nlinarith only [mul_le_mul_of_nonneg_right hx hy0]).trans hxy

end PlanarArxiv.KSPeakAlgebra
