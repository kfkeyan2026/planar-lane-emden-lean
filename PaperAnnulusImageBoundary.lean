import PaperAnnulusImageHarmonic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Metric Complex
open scoped Topology ComplexConjugate
namespace PlanarArxiv.AnnularGreen

private theorem re_sub_dilation {r:ℝ} (hr:0<r) (hr1:r<1) {w:ℂ} (hw:‖w‖<1) :
    (logSeries (r^2) w).re - (logSeries (r^2) ((r:ℂ)^2*w)).re = -Real.log ‖1-w‖ := by
  have ht:r^2<1:=by nlinarith [mul_pos (sub_pos.mpr hr1) (show 0<1+r by linarith)]
  simpa only [Complex.ofReal_pow,Complex.sub_re,Complex.neg_re,Complex.log_re] using
    congrArg Complex.re (logSeries_sub_dilation (sq_nonneg r) ht hw)

private theorem circle_conj {z:ℂ} {r:ℝ} (hz:‖z‖=r) (hr:0<r):conj z=(r:ℂ)^2/z := by
  apply (eq_div_iff (norm_ne_zero_iff.mp (hz.trans_ne hr.ne'))).2
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,Complex.ofReal_pow]

theorem imageRegular_outer {r:ℝ} {a z:ℂ} (hr:0<r) (ha:r<‖a‖) (ha1:‖a‖<1) (hz:‖z‖=1):
    imageRegular r a z= -Real.log ‖z-a‖ := by
  have hna:a≠0:=norm_ne_zero_iff.mp (hr.trans ha).ne'
  have hnca:conj a≠0:=by simpa using hna
  have hnz:z≠0:=norm_ne_zero_iff.mp (by rw [hz];norm_num)
  have hc:conj z=1/z:=by simpa using circle_conj hz zero_lt_one
  let w:=conj a*z
  have hw:‖w‖<1:=by simpa only [w,norm_mul,Complex.norm_conj,hz,mul_one] using ha1
  have hBC:(r:ℂ)^2/(conj a*z)=conj ((r:ℂ)^2*z/a):=by
    simp only [map_div₀,map_mul,map_pow,Complex.conj_ofReal,hc]
    field_simp
  have hD:(r:ℂ)^2*a/z=conj ((r:ℂ)^2*w):=by
    simp only [w,map_mul,map_pow,Complex.conj_ofReal,Complex.conj_conj,hc];ring
  have he:1-w=conj (z-a)*z:=by
    simp only [w,map_sub,sub_mul,hc];field_simp
  have hnorm:‖1-w‖=‖z-a‖:=by rw [he,norm_mul,Complex.norm_conj,hz,mul_one]
  unfold imageRegular imageSum
  rw [hz,Real.log_one,mul_zero,zero_add,hBC,hD,logSeries_conj,logSeries_conj]
  simp only [Complex.add_re,Complex.sub_re,Complex.conj_re]
  have hh:=re_sub_dilation hr (ha.trans ha1) hw
  rw [hnorm] at hh
  dsimp only [w] at *
  linarith

theorem imageRegular_inner {r:ℝ} {a z:ℂ} (hr:0<r) (ha:r<‖a‖) (ha1:‖a‖<1) (hz:‖z‖=r):
    imageRegular r a z= -Real.log ‖z-a‖ := by
  have hr1:=ha.trans ha1
  have hna:a≠0:=norm_ne_zero_iff.mp (hr.trans ha).ne'
  have hnca:conj a≠0:=by simpa using hna
  have hnz:z≠0:=norm_ne_zero_iff.mp (by rw [hz];exact hr.ne')
  have hnr:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
  have hc:=circle_conj hz hr
  let w:=z/a
  have hw:‖w‖<1:=by rw [show ‖w‖=r/‖a‖ by simp [w,hz]];exact (div_lt_one (hr.trans ha)).mpr ha
  have hAD:(r:ℂ)^2*a/z=conj (conj a*z):=by
    simp only [map_mul,Complex.conj_conj,hc];ring
  have hB:(r:ℂ)^2/(conj a*z)=conj w:=by simp only [w,map_div₀,hc];field_simp
  have hC:(r:ℂ)^2*z/a=(r:ℂ)^2*w:=by dsimp [w];ring
  have hza:z-a≠0:=sub_ne_zero.mpr (fun h=>by have := congrArg norm h;linarith)
  have hnorm:‖1-w‖=‖z-a‖/‖a‖:=by
    have he:1-w=(a-z)/a:=by dsimp [w];field_simp
    rw [he,norm_div,norm_sub_rev]
  have hh:=re_sub_dilation hr hr1 hw
  rw [hnorm,Real.log_div (norm_ne_zero_iff.mpr hza) (norm_ne_zero_iff.mpr hna)] at hh
  unfold imageRegular imageSum
  rw [hz,div_mul_cancel₀ _ (Real.log_neg hr hr1).ne,hAD,hB,hC,logSeries_conj,logSeries_conj]
  simp only [Complex.add_re,Complex.sub_re,Complex.conj_re]
  linarith

end PlanarArxiv.AnnularGreen
