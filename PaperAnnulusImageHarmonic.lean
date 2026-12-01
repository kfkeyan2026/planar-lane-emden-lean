import PaperAnnulusLogSeries

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Metric Complex InnerProductSpace
open scoped Topology ComplexConjugate
namespace PlanarArxiv.AnnularGreen

def imageSum (r:ℝ) (a z:ℂ):ℂ:=
  logSeries (r^2) (conj a*z) + logSeries (r^2) ((r:ℂ)^2/(conj a*z)) -
  logSeries (r^2) ((r:ℂ)^2*z/a) - logSeries (r^2) ((r:ℂ)^2*a/z)

/-- The regular part multiplied by 2π for the outer unit radius. -/
def imageRegular (r:ℝ) (a z:ℂ):ℝ:=
  (-Real.log ‖a‖/Real.log r)*Real.log ‖z‖ + (imageSum r a z).re

theorem imageArg_bounds {r:ℝ} {a z:ℂ} (hr:0<r) (ha:r<‖a‖) (ha1:‖a‖<1) (hz:r≤‖z‖) (hz1:‖z‖≤1):
    ‖conj a*z‖<1 ∧ ‖(r:ℂ)^2/(conj a*z)‖<1 ∧ ‖(r:ℂ)^2*z/a‖<1 ∧ ‖(r:ℂ)^2*a/z‖<1:=by
  have hr1:=ha.trans ha1
  have haz:=hr.trans ha
  have hzz:=hr.trans_le hz
  have hr₂:r^2<r:=by nlinarith [mul_pos hr (sub_pos.mpr hr1)]
  simp only [norm_mul,norm_div,norm_pow,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
    div_lt_one (mul_pos haz hzz),div_lt_one haz,div_lt_one hzz]
  refine ⟨(mul_le_mul_of_nonneg_left hz1 haz.le).trans_lt (by simpa using ha1),?_,?_,?_⟩
  · nlinarith [mul_pos (sub_pos.mpr ha) hzz,mul_nonneg hr.le (sub_nonneg.mpr hz)]
  · nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hz1)]
  · nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr ha1.le)]

theorem imageSum_analytic {r:ℝ} {a z:ℂ} (hr:0<r) (ha:r<‖a‖) (ha1:‖a‖<1) (hz:r≤‖z‖) (hz1:‖z‖≤1):
    AnalyticAt ℂ (imageSum r a) z := by
  obtain ⟨hA,hB,hC,hD⟩:=imageArg_bounds hr ha ha1 hz hz1
  have hq:r^2<1:=by nlinarith [mul_pos (sub_pos.mpr (ha.trans ha1)) (show 0<1+r by linarith)]
  have hna:a≠0:=norm_ne_zero_iff.mp (hr.trans ha).ne'
  have hnz:z≠0:=norm_ne_zero_iff.mp (hr.trans_le hz).ne'
  have hprod:conj a*z≠0:=mul_ne_zero (by simpa using hna) hnz
  have ha₁:AnalyticAt ℂ (fun w:ℂ=>conj a*w) z:=by fun_prop
  have ha₂:AnalyticAt ℂ (fun w:ℂ=>(r:ℂ)^2/(conj a*w)) z:=analyticAt_const.div ha₁ hprod
  have ha₃:AnalyticAt ℂ (fun w:ℂ=>(r:ℂ)^2*w/a) z:=by fun_prop
  have ha₄:AnalyticAt ℂ (fun w:ℂ=>(r:ℂ)^2*a/w) z:=analyticAt_const.div analyticAt_id hnz
  exact ((((logSeries_analyticAt (sq_nonneg r) hq hA).comp (f:=fun w=>conj a*w) ha₁).add
    ((logSeries_analyticAt (sq_nonneg r) hq hB).comp (f:=fun w=>(r:ℂ)^2/(conj a*w)) ha₂)).sub
    ((logSeries_analyticAt (sq_nonneg r) hq hC).comp (f:=fun w=>(r:ℂ)^2*w/a) ha₃)).sub
    ((logSeries_analyticAt (sq_nonneg r) hq hD).comp (f:=fun w=>(r:ℂ)^2*a/w) ha₄)

theorem imageRegular_harmonic {r:ℝ} {a z:ℂ} (hr:0<r) (ha:r<‖a‖) (ha1:‖a‖<1) (hz:r≤‖z‖) (hz1:‖z‖≤1):
    HarmonicAt (imageRegular r a) z := by
  have hnz:z≠0:=norm_ne_zero_iff.mp (hr.trans_le hz).ne'
  exact ((analyticAt_id (𝕜:=ℂ)).harmonicAt_log_norm hnz).const_smul.add
    (imageSum_analytic hr ha ha1 hz hz1).harmonicAt_re

end PlanarArxiv.AnnularGreen
