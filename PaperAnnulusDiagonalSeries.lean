import PaperAnnulusPerronFormula
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Metric Complex
open scoped Topology ComplexConjugate
namespace PlanarArxiv.AnnularGreen

def realLogSeries (t s:ℝ):ℝ:=∑'n:ℕ,logCoeff t n*s^n

theorem logSeries_ofReal (t s:ℝ):logSeries t (s:ℂ)=(realLogSeries t s:ℂ):=by
  simp only [realLogSeries,logSeries,Complex.ofReal_tsum,Complex.ofReal_mul,Complex.ofReal_pow]

theorem realLogSeries_summable {t s:ℝ} (ht:0≤t) (ht1:t<1) (hs:0 ≤ s) (hs1:s<1):
    Summable (fun n:ℕ=>logCoeff t n*s^n):=by
  apply Summable.of_nonneg_of_le (fun n=>mul_nonneg (logCoeff_bounds ht ht1 n).1 (pow_nonneg hs n))
    (fun n=>mul_le_mul_of_nonneg_right (logCoeff_bounds ht ht1 n).2 (pow_nonneg hs n))
    ((summable_geometric_of_lt_one hs hs1).mul_left (1-t)⁻¹)

def logRadialCorrection (r u:ℝ):ℝ:=
  realLogSeries (r^2) (Real.exp (2*u)) + realLogSeries (r^2) (r^2*Real.exp (-2*u))
  - 2*realLogSeries (r^2) (r^2)

theorem imageRegular_diagonal {r:ℝ} {a:ℂ} (h:0<‖a‖):
    imageRegular r a a =
    -(Real.log ‖a‖)^2/Real.log r + logRadialCorrection r (Real.log ‖a‖) := by
  have hna:a≠0:=norm_ne_zero_iff.mp h.ne'
  have hA:conj a*a=((‖a‖^2:ℝ):ℂ):=by rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have he : Real.exp (2*Real.log ‖a‖)=‖a‖^2:=by rw [two_mul,Real.exp_add,Real.exp_log h,pow_two]
  have hei:Real.exp (-2*Real.log ‖a‖)=(‖a‖^2)⁻¹:=by rw [neg_mul,Real.exp_neg,he]
  have hC:(r:ℂ)^2*a/a=((r^2:ℝ):ℂ):=by rw [mul_div_cancel_right₀ _ hna,Complex.ofReal_pow]
  have hB:(r:ℂ)^2/((‖a‖^2:ℝ):ℂ)=((r^2*(‖a‖^2)⁻¹:ℝ):ℂ):=by push_cast;ring
  simp only [imageRegular,imageSum,logRadialCorrection,hA,hC,hB,he,hei,logSeries_ofReal,
    Complex.add_re,Complex.sub_re,Complex.ofReal_re]
  ring

theorem annularRegular_diagonal {r b:ℝ} {a:ℂ} (hb:0<b) (ha:0<‖a‖):
    annularRegular r b a a =
    (-(Real.log (‖a‖/b))^2/Real.log (r/b) + logRadialCorrection (r/b) (Real.log (‖a‖/b)) -
      Real.log b)/(2*Real.pi) := by
  have he:‖a/(b:ℂ)‖=‖a‖/b:=by simp [abs_of_pos hb]
  unfold annularRegular
  rw [imageRegular_diagonal (by rw [he];exact div_pos ha hb),he]

/-- A positive Fourier coefficient times an exponential of a linear
function of the log radius is convex, for either sign of the slope. -/
private theorem expTerm_jensen {c s x y a b:ℝ} (hc:0≤c) (ha:0≤a) (hb:0≤b) (hab:a+b=1) (n:ℕ):
    (c*Real.exp (s*(a*x+b*y)))^n ≤ a*(c*Real.exp (s*x))^n + b*(c*Real.exp (s*y))^n := by
  have h:=convexOn_exp.2 (Set.mem_univ ((n:ℝ)*(s*x))) (Set.mem_univ ((n:ℝ)*(s*y))) ha hb hab
  simp only [smul_eq_mul] at h
  have he (z:ℝ):(c*Real.exp (s*z))^n=c^n*Real.exp ((n:ℝ)*(s*z)):=by
    rw [mul_pow,Real.exp_nat_mul]
  rw [he,he,he,show (n:ℝ)*(s*(a*x+b*y))=a*((n:ℝ)*(s*x))+b*((n:ℝ)*(s*y)) by ring]
  nlinarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hc n)]

private theorem realLogSeries_convex_exp {t c s:ℝ} (ht:0≤t) (ht1:t<1) (hc:0≤c) {I:Set ℝ}
    (hI:Convex ℝ I) (hsmall:∀x∈I,c*Real.exp (s*x)<1):
    ConvexOn ℝ I (fun x=>realLogSeries t (c*Real.exp (s*x))) := by
  refine ⟨hI,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have hs z (hz:z∈I):=realLogSeries_summable ht ht1 (mul_nonneg hc (Real.exp_pos _).le) (hsmall z hz)
  have hxy:a*x+b*y∈I:=hI hx hy ha hb hab
  unfold realLogSeries
  rw [←(hs x hx).tsum_mul_left,←(hs y hy).tsum_mul_left,
    ←((hs x hx).mul_left a).tsum_add ((hs y hy).mul_left b)]
  apply (hs _ hxy).tsum_le_tsum _ (((hs x hx).mul_left a).add ((hs y hy).mul_left b))
  intro n
  nlinarith only [mul_le_mul_of_nonneg_left (expTerm_jensen (s:=s) (x:=x) (y:=y) hc ha hb hab n)
    (logCoeff_bounds ht ht1 n).1]

theorem logRadialCorrection_convex {r:ℝ} (hr:0<r) (hr1:r<1):
    ConvexOn ℝ (Ioo (Real.log r) 0) (logRadialCorrection r) := by
  have ht:r^2<1:=by nlinarith [mul_pos (sub_pos.mpr hr1) (show 0<1+r by linarith)]
  have h₁:=realLogSeries_convex_exp (t:=r^2) (c:=1) (s:=2) (sq_nonneg r) ht zero_le_one
    (convex_Ioo (Real.log r) 0) (fun x hx=>by rw [one_mul,Real.exp_lt_one_iff];linarith [hx.2])
  have h₂:=realLogSeries_convex_exp (t:=r^2) (c:=r^2) (s:= -2) (sq_nonneg r) ht (sq_nonneg r)
    (convex_Ioo (Real.log r) 0) (fun x hx=>by
      rw [←Real.exp_log (sq_pos_of_pos hr),←Real.exp_add,Real.exp_lt_one_iff,Real.log_pow]
      norm_num
      linarith [hx.1])
  apply ((h₁.add h₂).add_const (-(2*realLogSeries (r^2) (r^2)))).congr
  intro x _
  simp only [Pi.add_apply,one_mul,logRadialCorrection,sub_eq_add_neg]

end PlanarArxiv.AnnularGreen
