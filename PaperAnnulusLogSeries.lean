import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Metric Complex
open scoped Topology ComplexConjugate
namespace PlanarArxiv.AnnularGreen

/-- Fourier coefficients of the annular harmonic image potential. The
parameter t is the squared inner-to-outer radius ratio. -/
def logCoeff (t:ℝ) (n:ℕ):ℝ:=((n:ℝ)*(1-t^n))⁻¹

def logSeries (t:ℝ) (z:ℂ):ℂ:=∑'n:ℕ,(logCoeff t n:ℂ)*z^n

theorem logCoeff_bounds {t:ℝ} (ht:0≤t) (ht1:t<1) (n:ℕ):
    0≤logCoeff t n ∧ logCoeff t n≤(1-t)⁻¹ := by
  cases n with
  | zero => simp [logCoeff,sub_nonneg.mpr ht1.le]
  | succ n =>
    have hpow:t^(n+1)≤t:=by simpa using pow_le_pow_of_le_one ht ht1.le (show 1≤n+1 by omega)
    have hn:1≤((n+1:ℕ):ℝ):=by exact_mod_cast (show 1≤n+1 by omega)
    have hden:1-t ≤ ((n+1:ℕ):ℝ)*(1-t^(n+1)):=by nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0≤1-t^(n+1) by linarith)]
    exact ⟨inv_nonneg.mpr (by linarith),inv_anti₀ (by linarith) hden⟩

private theorem term_bound {t r:ℝ} (ht:0≤t) (ht1:t<1) {z:ℂ} (hz:‖z‖≤r) (n:ℕ):
    ‖(logCoeff t n:ℂ)*z^n‖≤(1-t)⁻¹*r^n := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (logCoeff_bounds ht ht1 n).1,norm_pow]
  exact mul_le_mul (logCoeff_bounds ht ht1 n).2 (pow_le_pow_left₀ (norm_nonneg z) hz n)
    (pow_nonneg (norm_nonneg z) _) (inv_nonneg.mpr (by linarith))

theorem summable_logSeries {t:ℝ} (ht:0≤t) (ht1:t<1) {z:ℂ} (hz:‖z‖<1) :
    Summable (fun n:ℕ=>(logCoeff t n:ℂ)*z^n) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (1-t)⁻¹)
    (fun n=>term_bound ht ht1 le_rfl n)

theorem logSeries_analyticAt {t:ℝ} (ht:0≤t) (ht1:t<1) {z:ℂ} (hz:‖z‖<1) :
    AnalyticAt ℂ (logSeries t) z := by
  obtain ⟨r,hr,hr1⟩:=exists_between hz
  have hr₀:0≤r:=(norm_nonneg z).trans hr.le
  have hd:DifferentiableOn ℂ (logSeries t) (ball 0 r):=by
    apply Complex.differentiableOn_tsum_of_summable_norm ((summable_geometric_of_lt_one hr₀ hr1).mul_left (1-t)⁻¹)
    · intro n
      fun_prop
    · exact isOpen_ball
    · intro n w hw
      exact term_bound ht ht1 (by simpa [mem_ball] using (mem_ball.mp hw).le : ‖w‖≤r) n
  exact (hd.analyticOnNhd isOpen_ball) z (by simpa [mem_ball] using hr)

theorem logSeries_conj (t:ℝ) (z:ℂ):logSeries t (conj z)=conj (logSeries t z):=by
  simp [logSeries,Complex.conj_tsum]

/-- The difference telescopes to the ordinary complex logarithm. -/
theorem logSeries_sub_dilation {t:ℝ} (ht:0≤t) (ht1:t<1) {z:ℂ} (hz:‖z‖<1):
    logSeries t z-logSeries t ((t:ℂ)*z) = -Complex.log (1-z) := by
  have htz:‖(t:ℂ)*z‖<1:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_right ht1.le (norm_nonneg z)).trans_lt (by simpa using hz)
  have hs:=(summable_logSeries ht ht1 hz).hasSum.sub (summable_logSeries ht ht1 htz).hasSum
  have heq:(fun n:ℕ=>(logCoeff t n:ℂ)*z^n-(logCoeff t n:ℂ)*((t:ℂ)*z)^n)=(fun n:ℕ=>z^n/n):=by
    funext n
    cases n with
    | zero => simp [logCoeff]
    | succ n =>
      have hn:((n+1:ℕ):ℂ)≠0:=by exact_mod_cast Nat.succ_ne_zero n
      have hp:0<1-t^(n+1):=sub_pos.mpr (pow_lt_one₀ ht ht1 (by omega))
      have hd:(1-(t:ℂ)^(n+1))≠0:=by exact_mod_cast hp.ne'
      simp only [logCoeff,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,
        Complex.ofReal_pow,Complex.ofReal_natCast,mul_pow]
      field_simp
  rw [heq] at hs
  exact hs.unique (Complex.hasSum_taylorSeries_neg_log hz)

end PlanarArxiv.AnnularGreen
