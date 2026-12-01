import GreenQuotientAsymptotics

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarPDE.LeastEnergy

theorem harmonic_exponent_normalization {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    0 < 2*p*q/(p+q) ∧
      1-(1/(p+1)+1/(q+1)) ≤ (2*p*q/(p+q))*(1/(p+1)+1/(q+1))/2 ∧
      (2*p*q/(p+q))*(1/(p+1)+1/(q+1))/2 ≤ 1 := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hsum : 0 < p+q := by positivity
  have hpp : 0 < p+1 := by linarith
  have hqp : 0 < q+1 := by linarith
  have he : (2*p*q/(p+q))*(1/(p+1)+1/(q+1))/2 =
      (p*q*(p+q+2))/((p+q)*(p+1)*(q+1)) := by field_simp; ring
  have he' : 1-(1/(p+1)+1/(q+1)) = (p*q-1)/((p+1)*(q+1)) := by field_simp; ring
  refine ⟨by positivity,?_,?_⟩
  · rw [he,he']
    apply (div_le_div_iff₀ (mul_pos hpp hqp) (by positivity)).mpr
    nlinarith [mul_pos hp0 hq0]
  · rw [he]
    apply (div_le_one (by positivity)).mpr
    nlinarith [mul_pos hp0 hq0]

theorem minimum_exponent_sigma_bounds {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    2 ≤ min p q ∧ 1/(min p q+1) ≤ 1/(p+1)+1/(q+1) ∧
      1/(p+1)+1/(q+1) ≤ 2/(min p q) := by
  have hm : 2 ≤ min p q := le_min hp hq
  have hm0 : 0 < min p q := by linarith
  have hp0 : 0 < p+1 := by linarith
  have hq0 : 0 < q+1 := by linarith
  refine ⟨hm,?_,?_⟩
  · rcases le_total p q with hh|hh
    · rw [min_eq_left hh]
      linarith [one_div_pos.mpr hq0]
    · rw [min_eq_right hh]
      linarith [one_div_pos.mpr hp0]
  · have ha : 1/(p+1) ≤ 1/(min p q) :=
      one_div_le_one_div_of_le hm0 (by linarith [min_le_left p q])
    have hb : 1/(q+1) ≤ 1/(min p q) :=
      one_div_le_one_div_of_le hm0 (by linarith [min_le_right p q])
    calc
      _ ≤ 1/(min p q)+1/(min p q) := add_le_add ha hb
      _ = 2/(min p q) := by ring

/-- Uniform conversion of the true exponent error, without a ratio bound. -/
theorem sigma_log_le_minimum_rate {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (1/(p+1)+1/(q+1))*Real.log (Real.exp 1/(1/(p+1)+1/(q+1))) ≤
      (2*(1/Real.log 2+2))*Real.log (min p q)/(min p q) := by
  let σ := 1/(p+1)+1/(q+1)
  let m := min p q
  obtain ⟨hσ,hσu⟩ := GreenQuotient.exponent_sigma_bounds hp hq
  obtain ⟨hm,hlow,hupp⟩ := minimum_exponent_sigma_bounds hp hq
  have hm0 : 0 < m := by dsimp [m]; linarith
  have hm1 : 0 < m+1 := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlm : Real.log 2 ≤ Real.log m := Real.log_le_log (by norm_num) hm
  have hlogm : 0 < Real.log m := hlog2.trans_le hlm
  have hL : 0 ≤ Real.log (Real.exp 1/σ) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hσ.ne',Real.log_exp]
    have hh := Real.log_nonpos hσ.le (by linarith : σ ≤ 1)
    linarith
  have hlinv : 1/σ ≤ m+1 := by
    have hh := one_div_le_one_div_of_le (by positivity : 0 < 1/(m+1)) hlow
    simpa only [one_div_one_div] using hh
  have hlogbound : Real.log (Real.exp 1/σ) ≤ 1+2*Real.log m := by
    have hh := Real.log_le_log (by positivity : 0 < 1/σ) hlinv
    rw [one_div,Real.log_inv] at hh
    have hm2 : m+1 ≤ m*m := by nlinarith
    have hh2 := Real.log_le_log hm1 hm2
    rw [Real.log_mul hm0.ne' hm0.ne'] at hh2
    rw [Real.log_div (Real.exp_pos 1).ne' hσ.ne',Real.log_exp]
    linarith
  have hunit : 1 ≤ (1/Real.log 2)*Real.log m := by
    have hh : 1 ≤ Real.log m/Real.log 2 :=
      (le_div_iff₀ hlog2).mpr (by simpa only [one_mul] using hlm)
    simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm] using hh
  have hLb : Real.log (Real.exp 1/σ) ≤ (1/Real.log 2+2)*Real.log m := by
    nlinarith only [hlogbound,hunit]
  calc
    σ*Real.log (Real.exp 1/σ) ≤ (2/m)*((1/Real.log 2+2)*Real.log m) :=
      mul_le_mul hupp hLb hL (by positivity)
    _ = (2*(1/Real.log 2+2))*Real.log m/m := by ring

end PlanarPDE.LeastEnergy
