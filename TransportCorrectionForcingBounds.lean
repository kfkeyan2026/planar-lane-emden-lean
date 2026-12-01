import ResidualWeightFacts

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
open scoped BigOperators
namespace RadialPower.TransportCorrection
open Residual
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem pair_abs_le_starGauge_mul {Ω : Set E} {w f g : E → ℝ}
    (hf : BddAbove ((fun x => |f x|/w x) '' Ω))
    (hg : BddAbove ((fun x => |g x|/w x) '' Ω))
    {x : E} (hx : x∈Ω) (hw : 0<w x) :
    |f x| +|g x| ≤ (starGauge Ω w f+starGauge Ω w g)*w x := by
  have h1 := (div_le_iff₀ hw).mp (le_csSup hf ⟨x,hx,rfl⟩)
  have h2 := (div_le_iff₀ hw).mp (le_csSup hg ⟨x,hx,rfl⟩)
  simpa only [starGauge,add_mul] using add_le_add h1 h2

/-- All four actual source types combine in the manuscript's sum of two
weighted supremum norms. The coefficient derivative itself is retained on
the left of the augmented equation and is not estimated here. -/
theorem correction_forcing_star_bound {ι : Type*} [Fintype ι]
    {Ω : Set E} {w dA dB dU dV rU rV kU kV : E → ℝ}
    (c : ι → ℝ) (dQ : ι → E → ℝ)
    {p ε A D R K Q Cc : ℝ} (hp : 1≤p) (hε : 0≤ε)
    (hA : 0≤A) (hD : 0≤D) (hR : 0≤R) (hK : 0≤K) (hQ : 0≤Q) (hCc : 0≤Cc)
    (hw : ∀x∈Ω,0<w x)
    (hpot : ∀x∈Ω,|dA x| +|dB x|≤A*p*ε*w x)
    (hbg : ∀x∈Ω,|dU x| +|dV x|≤D/p)
    (hres : ∀x∈Ω,|rU x| +|rV x|≤(R*ε/p)*w x)
    (hcomm : ∀x∈Ω,|kU x| +|kV x|≤K*ε*w x)
    (htest : ∀i x,x∈Ω → |dQ i x|≤Q*w x)
    (hc : (∑i,|c i|)≤Cc*ε/p) :
    let HU := fun x => dA x*dV x-rU x-kU x+∑i,c i*dQ i x
    let HV := fun x => dB x*dU x-rV x-kV x+∑i,c i*dQ i x
    BddAbove ((fun x => |HU x|/w x) '' Ω) ∧
      BddAbove ((fun x => |HV x|/w x) '' Ω) ∧
      starGauge Ω w HU+starGauge Ω w HV ≤ 2*(A*D+R+K+2*Q*Cc)*ε := by
  classical
  intro HU HV
  have hp0 : 0<p := lt_of_lt_of_le zero_lt_one hp
  have hconstant : 0≤(A*D+R+K+2*Q*Cc)*ε := by positivity
  have he := paired_starGauge_bound hconstant hw (f:=HU) (g:=HV) ?_
  · exact ⟨he.1,he.2.1,he.2.2.trans_eq (by ring)⟩
  intro x hx
  have hw0 := hw x hx
  have hprod : |dA x*dV x| +|dB x*dU x|≤A*D*ε*w x := by
    rw [abs_mul,abs_mul]
    have h1 : |dA x| *|dV x| +|dB x| *|dU x|≤
        (|dA x| +|dB x|)*(|dU x| +|dV x|) := by
      nlinarith [mul_nonneg (abs_nonneg (dA x)) (abs_nonneg (dU x)),
        mul_nonneg (abs_nonneg (dB x)) (abs_nonneg (dV x))]
    have h2 := mul_le_mul (hpot x hx) (hbg x hx)
      (by positivity : 0≤|dU x| +|dV x|) (by positivity : 0≤A*p*ε*w x)
    exact h1.trans (h2.trans_eq (by field_simp))
  have hcoef : (∑i,|c i|)≤Cc*ε := hc.trans (div_le_self (by positivity) hp)
  have hsum : |∑i,c i*dQ i x|≤Q*Cc*ε*w x := by
    calc
      _ ≤ ∑i,|c i*dQ i x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑i,|c i| *(Q*w x) := Finset.sum_le_sum (fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (htest i x hx) (abs_nonneg _))
      _ = (∑i,|c i|)*(Q*w x) := (Finset.sum_mul _ _ _).symm
      _ ≤ (Cc*ε)*(Q*w x) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = _ := by ring
  have hres' : |rU x| +|rV x|≤R*ε*w x := (hres x hx).trans
    (mul_le_mul_of_nonneg_right (div_le_self (by positivity) hp) hw0.le)
  have hpoint : |HU x| +|HV x|≤(A*D+R+K+2*Q*Cc)*ε*w x := by
    have hU := abs_add_le (dA x*dV x-rU x-kU x) (∑i,c i*dQ i x)
    have hV := abs_add_le (dB x*dU x-rV x-kV x) (∑i,c i*dQ i x)
    have hsub (s t:ℝ) : |s-t|≤|s|+|t| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le s (-t)
    have hU1 := hsub (dA x*dV x-rU x) (kU x)
    have hV1 := hsub (dB x*dU x-rV x) (kV x)
    have hU2 := hsub (dA x*dV x) (rU x)
    have hV2 := hsub (dB x*dU x) (rV x)
    dsimp only [HU,HV]
    nlinarith [hcomm x hx]
  exact (div_le_iff₀ hw0).mpr hpoint

end RadialPower.TransportCorrection

