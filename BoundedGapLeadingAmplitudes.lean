import BoundedGapLeadingRates

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
namespace RadialPower.BoundedGap
open FineScales ProjectionCell ProjectedLinear

/-- Both actual limiting amplitudes have the opposite signed first-order
bounded-gap shifts, with a single explicit second-order error. -/
theorem signed_gap_leading_amplitudes {p θ Θ:ℝ}
    (hp:0<p) (hΘ:0≤Θ) (hθ:|θ|≤Θ) (hl:2*Θ≤p) :
    let κ:=1+θ/p
    |Real.exp (1/(1+κ))/Real.exp (1/2)-(1-θ/(4*p))|+
      |Real.exp (κ/(1+κ))/Real.exp (1/2)-(1+θ/(4*p))|≤
      (5/2)*Θ^2/p^2 := by
  intro κ
  have rates:=signed_gap_leading_rates hp hΘ hθ hl
  have hθb:=abs_le.mp hθ
  have hden:0<2*p+θ:=by linarith
  have hdenp:p≤2*p+θ:=by linarith
  have hden':p*2+θ≠0:=by linarith
  have hplus:1+κ=(2*p+θ)/p:=by
    dsimp [κ]
    field_simp
    ring
  have hu:1/(1+κ)-1/2= -θ/(2*(2*p+θ)):=by
    rw [hplus]
    field_simp [hp.ne',hden.ne',hden']
    ring
  have hv:κ/(1+κ)-1/2=θ/(2*(2*p+θ)):=by
    rw [hplus]
    dsimp [κ]
    field_simp [hp.ne',hden.ne',hden']
    ring
  have hbound:|θ|/(2*(2*p+θ))≤Θ/p:=by
    calc
      |θ|/(2*(2*p+θ))≤Θ/(2*(2*p+θ)):=
        div_le_div_of_nonneg_right hθ (by positivity)
      _≤Θ/p:=div_le_div_of_nonneg_left hΘ hp (by linarith)
  have hsmallU:|Real.log (Real.exp (1/(1+κ)))-(1/2)|≤Θ/p:=by
    rw [Real.log_exp,hu,abs_div,abs_neg,abs_of_pos (by positivity : 0<2*(2*p+θ))]
    exact hbound
  have hsmallV:|Real.log (Real.exp (κ/(1+κ)))-(1/2)|≤Θ/p:=by
    rw [Real.log_exp,hv,abs_div,abs_of_pos (by positivity : 0<2*(2*p+θ))]
    exact hbound
  have ht:0≤Θ/p:=div_nonneg hΘ hp.le
  have ht1:Θ/p≤1:=(div_le_one hp).mpr (by linarith)
  have herrU:|Real.log (Real.exp (1/(1+κ)))-1/2-(-θ/(4*p))|≤Θ^2/(4*p^2):=by
    simpa only [Real.log_exp,sub_neg_eq_add,neg_div] using rates.2.2.2.1
  have herrV:|Real.log (Real.exp (κ/(1+κ)))-1/2-θ/(4*p)|≤Θ^2/(4*p^2):=by
    simpa only [Real.log_exp] using rates.2.2.2.2
  have hU:=exp_log_first_order_transfer (Real.exp_pos (1/(1+κ))) ht ht1 hsmallU herrU
  have hV:=exp_log_first_order_transfer (Real.exp_pos (κ/(1+κ))) ht ht1 hsmallV herrV
  have he:0<Real.exp (1/2:ℝ):=Real.exp_pos _
  have hquot (X b:ℝ)
      (hx:|X-Real.exp (1/2)*(1+b)|≤Real.exp (1/2)*((Θ/p)^2+Θ^2/(4*p^2))) :
      |X/Real.exp (1/2)-(1+b)|≤(Θ/p)^2+Θ^2/(4*p^2):=by
    have hident:X/Real.exp (1/2)-(1+b)=(X-Real.exp (1/2)*(1+b))/Real.exp (1/2):=by
      field_simp
    rw [hident,abs_div,abs_of_pos he]
    exact (div_le_iff₀ he).mpr (by simpa only [mul_comm] using hx)
  have hUn:=hquot _ _ hU
  have hVn:=hquot _ _ hV
  have hadd:=add_le_add hUn hVn
  have hcoeff:(Θ/p)^2+Θ^2/(4*p^2)+((Θ/p)^2+Θ^2/(4*p^2))=(5/2)*Θ^2/p^2:=by ring
  rw [hcoeff] at hadd
  simpa only [neg_div,sub_eq_add_neg] using hadd

end RadialPower.BoundedGap
