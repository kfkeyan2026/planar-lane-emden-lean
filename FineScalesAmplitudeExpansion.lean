import FineScalesLogAmplitude
import FineScalesExpTransfer

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology
namespace RadialPower.FineScales
open ProjectionCell ProjectedLinear

theorem actual_amplitude_first_order {k₀ k₁ H : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hH : 0 ≤ H) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → |ell| ≤ H →
      2 ≤ p ∧ 2 ≤ κ * p ∧
      |amplitudeU p (κ*p) (p*concentrationRate κ+ell) -
        Real.exp (1/(1+κ))*(1+(-Real.log p+2*concentrationRate κ+2*ell)/(κ*p))| +
      |amplitudeV p (κ*p) (p*concentrationRate κ+ell) -
        Real.exp (κ/(1+κ))*(1+(-Real.log p-Real.log κ+2*concentrationRate κ/κ+2*ell)/p)|
      ≤ C*(1+Real.log p)^2/p^2 := by
  obtain ⟨P₀,C₀,hP₀,hC₀,hlog⟩:=explicit_amplitude_log_errors_uniform hk₀ hk hH
  obtain ⟨P₁,C₁,hP₁,hC₁,hfirst⟩:=actual_amplitude_log_first_order hk₀ hk hH
  have hlim:Tendsto (fun p:ℝ=>C₀*(1+Real.log p)/p) atTop (𝓝 0):=by
    simpa only [mul_div_assoc,mul_zero] using logarithmic_error_scale_tendsto.const_mul C₀
  obtain ⟨P₂,hP₂⟩:=eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max P₀ (max P₁ P₂),2*Real.exp 1*(C₀^2+C₁),
    hP₀.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ ell hp hκ hell
  obtain ⟨hp2,hq2,hLU,hLV⟩:=hlog p κ ell ((le_max_left _ _).trans hp) hκ hell
  have hp₁:P₁ ≤ p:=(le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hp₂:P₂ ≤ p:=(le_max_right _ _).trans ((le_max_right _ _).trans hp)
  have hF:=(hfirst p κ ell hp₁ hκ hell).2.2
  have hp0:0 < p:=by linarith
  have hκ0:0 < κ:=hk₀.trans_le hκ.1
  have hlogp:0 ≤ Real.log p:=Real.log_nonneg (by linarith)
  have hW:1 ≤ 1+Real.log p:=by linarith
  have ht:0 ≤ C₀*(1+Real.log p)/p:=by positivity
  have ht1:C₀*(1+Real.log p)/p ≤ 1:=(hP₂ p hp₂).le
  have hAU:0 < amplitudeU p (κ*p) (p*concentrationRate κ+ell):=Real.exp_pos _
  have hAV:0 < amplitudeV p (κ*p) (p*concentrationRate κ+ell):=Real.exp_pos _
  have hLU':|Real.log (amplitudeU p (κ*p) (p*concentrationRate κ+ell))-1/(1+κ)|
      ≤ C₀*(1+Real.log p)/p:=by
    simpa only [amplitudeU,Real.log_exp,concentrationRate] using hLU
  have hLV':|Real.log (amplitudeV p (κ*p) (p*concentrationRate κ+ell))-κ/(1+κ)|
      ≤ C₀*(1+Real.log p)/p:=by
    simpa only [amplitudeV,Real.log_exp,concentrationRate] using hLV
  have hFU:|Real.log (amplitudeU p (κ*p) (p*concentrationRate κ+ell))-1/(1+κ)-
      (-Real.log p+2*concentrationRate κ+2*ell)/(κ*p)| ≤ C₁*(1+Real.log p)/p^2:=by
    linarith [abs_nonneg (Real.log (amplitudeV p (κ*p) (p*concentrationRate κ+ell))-κ/(1+κ)-
      (-Real.log p-Real.log κ+2*concentrationRate κ/κ+2*ell)/p)]
  have hFV:|Real.log (amplitudeV p (κ*p) (p*concentrationRate κ+ell))-κ/(1+κ)-
      (-Real.log p-Real.log κ+2*concentrationRate κ/κ+2*ell)/p| ≤ C₁*(1+Real.log p)/p^2:=by
    linarith [abs_nonneg (Real.log (amplitudeU p (κ*p) (p*concentrationRate κ+ell))-1/(1+κ)-
      (-Real.log p+2*concentrationRate κ+2*ell)/(κ*p))]
  have hu:=exp_log_first_order_transfer hAU ht ht1 hLU' hFU
  have hv:=exp_log_first_order_transfer hAV ht ht1 hLV' hFV
  have heU:Real.exp (1/(1+κ)) ≤ Real.exp 1:=Real.exp_le_exp.mpr
    ((div_le_one (by positivity)).mpr (by linarith))
  have heV:Real.exp (κ/(1+κ)) ≤ Real.exp 1:=Real.exp_le_exp.mpr
    ((div_le_one (by positivity)).mpr (by linarith))
  have hpoly:(C₀*(1+Real.log p)/p)^2+C₁*(1+Real.log p)/p^2 ≤
      (C₀^2+C₁)*(1+Real.log p)^2/p^2:=by
    have hw:1+Real.log p ≤ (1+Real.log p)^2:=by nlinarith
    have hh:=mul_le_mul_of_nonneg_left hw hC₁.le
    have heq:(C₀*(1+Real.log p)/p)^2+C₁*(1+Real.log p)/p^2=
        (C₀^2*(1+Real.log p)^2+C₁*(1+Real.log p))/p^2:=by field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg p)
  refine ⟨hp2,hq2,?_⟩
  calc
    _ ≤ Real.exp (1/(1+κ))*((C₀*(1+Real.log p)/p)^2+C₁*(1+Real.log p)/p^2)+
        Real.exp (κ/(1+κ))*((C₀*(1+Real.log p)/p)^2+C₁*(1+Real.log p)/p^2):=add_le_add hu hv
    _ ≤ Real.exp 1*((C₀^2+C₁)*(1+Real.log p)^2/p^2)+
        Real.exp 1*((C₀^2+C₁)*(1+Real.log p)^2/p^2):=by
      exact add_le_add (mul_le_mul heU hpoly (by positivity) (Real.exp_pos _).le)
        (mul_le_mul heV hpoly (by positivity) (Real.exp_pos _).le)
    _ = _:=by ring

end RadialPower.FineScales
