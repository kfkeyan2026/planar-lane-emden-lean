import FinitePowerTail
import FiniteTailIntegralIdentity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
namespace RadialPower.DiskCompactRatio

/-- True finite-profile matching at a centered disk gives exact simultaneous
first boundary values; the logarithmic tails vanish there, not merely at infinity. -/
theorem centered_matching_exact_boundary {p q s L:ℝ}
    (hp:0<p) (hq:0<q) (hs:-q<s) (a:PowerSolution p q s)
    (hmatchU:q+tailC a-massA a*L=0)
    (hmatchV:p+tailD a-massB a*L=0) :
    a.u (Real.exp L)=-q ∧ a.v (Real.exp L)=-p ∧
    (∀r≥Real.exp L,powerSource p (a.v r)=0 ∧ powerSource q (a.u r)=0) ∧
    (∀r∈Ico 0 (Real.exp L),-q<a.u r ∧ -p<a.v r) ∧
    deriv a.u (Real.exp L)= -massA a/Real.exp L ∧
    deriv a.v (Real.exp L)= -massB a/Real.exp L := by
  let R:=Real.exp L
  have hR:0<R:=Real.exp_pos _
  have hlog:Real.log R=L:=Real.log_exp _
  have ht:=a.exact_logarithmic_tail hp hq hs
  have hcu:ContinuousOn (fun t=>powerSource p (a.v t)) (Ici 0):=
    a.negative_equation_u.continuous_source
  have hcv:ContinuousOn (fun t=>powerSource q (a.u t)) (Ici 0):=
    a.negative_equation_v.continuous_source
  have hU:=a.equation_u.tail_value_integral_identity hcu ht.1 ht.2.2.1 hR
  have hV:=a.equation_v.tail_value_integral_identity hcv ht.2.1 ht.2.2.2.1 hR
  have hu:a.u R+massA a*L-tailC a =
      -(∫t in Ioi R,t*Real.log (t/R)*powerSource p (a.v t)):=by
    simpa only [massA,tailC,a.initial_u,hlog] using hU
  have hv:a.v R+massB a*L-tailD a =
      -(∫t in Ioi R,t*Real.log (t/R)*powerSource q (a.u t)):=by
    simpa only [massB,tailD,a.initial_v,zero_add,hlog] using hV
  have hnonneg (f:ℝ→ℝ) (hf:∀t,0≤f t):0≤∫t in Ioi R,t*Real.log (t/R)*f t:=by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t htR
    change R < t at htR
    have ht0:0<t:=hR.trans htR
    exact mul_nonneg (mul_nonneg ht0.le (Real.log_nonneg ((le_div_iff₀ hR).mpr (by linarith)))) (hf t)
  have huR:a.u R≤-q:=by linarith [hnonneg (fun t=>powerSource p (a.v t)) (fun t=>powerSource_nonneg p (a.v t))]
  have hvR:a.v R≤-p:=by linarith [hnonneg (fun t=>powerSource q (a.u t)) (fun t=>powerSource_nonneg q (a.u t))]
  have hanti:=a.strict_and_limits hq hs
  have hzero:∀r≥R,powerSource p (a.v r)=0 ∧ powerSource q (a.u r)=0:=by
    intro r hr
    exact ⟨powerSource_zero hp ((hanti.2.1.antitoneOn hR.le (hR.le.trans hr) hr).trans hvR),
      powerSource_zero hq ((hanti.1.antitoneOn hR.le (hR.le.trans hr) hr).trans huR)⟩
  have htu:(∫t in Ioi R,t*Real.log (t/R)*powerSource p (a.v t))=0:=by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t htR
    simp only [(hzero t htR.le).1,mul_zero,Pi.zero_apply]
  have htv:(∫t in Ioi R,t*Real.log (t/R)*powerSource q (a.u t))=0:=by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t htR
    simp only [(hzero t htR.le).2,mul_zero,Pi.zero_apply]
  have huEq:a.u R= -q:=by rw [htu,neg_zero] at hu;linarith
  have hvEq:a.v R= -p:=by rw [htv,neg_zero] at hv;linarith
  refine ⟨huEq,hvEq,hzero,?_,?_,?_⟩
  · intro r hr
    have h₁:=hanti.1 hr.1 hR.le hr.2
    have h₂:=hanti.2.1 hr.1 hR.le hr.2
    rw [huEq] at h₁
    rw [hvEq] at h₂
    exact ⟨h₁,h₂⟩
  · have hd:=a.equation_u.tail_derivative_integral_identity ht.1 hR
    have hz:(∫t in Ioi R,t*powerSource p (a.v t))=0:=by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t htR
      simp only [(hzero t htR.le).1,mul_zero,Pi.zero_apply]
    change R*deriv a.u R+massA a=_ at hd
    rw [hz] at hd
    apply (eq_div_iff hR.ne').mpr
    nlinarith
  · have hd:=a.equation_v.tail_derivative_integral_identity ht.2.1 hR
    have hz:(∫t in Ioi R,t*powerSource q (a.u t))=0:=by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t htR
      simp only [(hzero t htR.le).2,mul_zero,Pi.zero_apply]
    change R*deriv a.v R+massB a=_ at hd
    rw [hz] at hd
    apply (eq_div_iff hR.ne').mpr
    nlinarith

end RadialPower.DiskCompactRatio
