import FineScalesAmplitudeExpansion

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
namespace RadialPower.BoundedGap
open ProjectionCell ProjectedLinear

/-- Uniform signed bounded-gap expansions of the exact reference exponent
and the two logarithmic limiting amplitudes. -/
theorem signed_gap_leading_rates {p θ Θ:ℝ}
    (hp:0<p) (hΘ:0≤Θ) (hθ:|θ|≤Θ) (hl:2*Θ≤p) :
    let κ:=1+θ/p
    1/2≤κ ∧ κ≤3/2 ∧
    |p*concentrationRate κ-p/4-θ/8|≤Θ^2/(8*p) ∧
    |1/(1+κ)-1/2+θ/(4*p)|≤Θ^2/(4*p^2) ∧
    |κ/(1+κ)-1/2-θ/(4*p)|≤Θ^2/(4*p^2) := by
  intro κ
  have hθb:=abs_le.mp hθ
  have hden:0<2*p+θ:=by linarith
  have hdenp:p≤2*p+θ:=by linarith
  have hklo:1/2≤κ:=by
    dsimp [κ]
    have hh:(-1/2:ℝ)≤θ/p:=(le_div_iff₀ hp).mpr (by linarith)
    linarith
  have hkhi:κ≤3/2:=by
    dsimp [κ]
    have hh:θ/p≤(1/2:ℝ):=(div_le_iff₀ hp).mpr (by linarith)
    linarith
  have hden':p*2+θ≠0:=by linarith
  have hplus:1+κ=(2*p+θ)/p:=by
    dsimp [κ]
    field_simp
    ring
  have hs:θ^2≤Θ^2:=by
    have hh:=mul_le_mul hθ hθ (abs_nonneg θ) hΘ
    simpa only [←pow_two,sq_abs] using hh
  have hscale:p*concentrationRate κ-p/4-θ/8= -(θ^2)/(8*(2*p+θ)):=by
    dsimp only [concentrationRate]
    rw [hplus]
    dsimp [κ]
    field_simp [hp.ne',hden.ne',hden']
    ring
  have hU:1/(1+κ)-1/2+θ/(4*p)=θ^2/(4*p*(2*p+θ)):=by
    rw [hplus]
    field_simp [hp.ne',hden.ne',hden']
    ring
  have hV:κ/(1+κ)-1/2-θ/(4*p)= -(θ^2)/(4*p*(2*p+θ)):=by
    rw [hplus]
    dsimp [κ]
    field_simp [hp.ne',hden.ne',hden']
    ring
  have hsmall:θ^2/(4*p*(2*p+θ))≤Θ^2/(4*p^2):=by
    calc
      θ^2/(4*p*(2*p+θ))≤Θ^2/(4*p*(2*p+θ)):=
        div_le_div_of_nonneg_right hs (by positivity)
      _≤Θ^2/(4*p^2):=by
        apply div_le_div_of_nonneg_left (sq_nonneg Θ) (by positivity)
        nlinarith
  refine ⟨hklo,hkhi,?_,?_,?_⟩
  · rw [hscale,abs_div,abs_neg,abs_of_nonneg (sq_nonneg θ),abs_of_pos (by positivity : 0<8*(2*p+θ))]
    exact (div_le_div_of_nonneg_right hs (by positivity)).trans
      (div_le_div_of_nonneg_left (sq_nonneg Θ) (by positivity) (by linarith))
  · rw [hU,abs_of_nonneg (by positivity : 0≤θ^2/(4*p*(2*p+θ)))]
    exact hsmall
  · rw [hV,abs_div,abs_neg,abs_of_nonneg (sq_nonneg θ),abs_of_pos (by positivity : 0<4*p*(2*p+θ))]
    exact hsmall

end RadialPower.BoundedGap
