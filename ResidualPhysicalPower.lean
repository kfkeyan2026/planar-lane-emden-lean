import PositivePowerLogDerivatives
import ProjectionAmplitudes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
namespace RadialPower.Residual
open PowerParameter ProjectionCell

theorem positivePowerLog_zero_eq_max_rpow {p:ℝ} (hp:0<p) (a:ℝ) :
    positivePowerLog 0 (a,p)=(max a 0)^p := by
  by_cases ha:0<a
  · simp only [positivePowerLog,ha,ite_true,pow_zero,mul_one,max_eq_left ha.le]
  · simp only [positivePowerLog,ha,ite_false,max_eq_right (le_of_not_gt ha),Real.zero_rpow hp.ne']

/-- Actual derivative of the positive-part source, including its threshold. -/
theorem powerSource_hasDerivAt {p:ℝ} (hp:1<p) (z:ℝ) :
    HasDerivAt (powerSource p) ((max (1+z/p) 0)^(p-1)) z := by
  have hp0:0<p:=by linarith
  have hd:HasDerivAt (fun t:ℝ=>1+t/p) (1/p) z:=
    ((hasDerivAt_id z).div_const p).const_add 1
  have hh:HasDerivAt (fun t:ℝ=>positivePowerLog 0 (1+t/p,p))
      (positivePowerLogDa 0 (1+z/p,p)*(1/p)) z:=
    (positivePowerLog_hasDerivAt_a 0 hp).comp z hd
  have he:(fun t:ℝ=>positivePowerLog 0 (1+t/p,p))=powerSource p:=by
    funext t
    exact positivePowerLog_zero_eq_max_rpow hp0 _
  rw [he] at hh
  convert! hh using 1
  simp only [positivePowerLogDa,Nat.cast_zero,zero_mul,add_zero,
    positivePowerLog_zero_eq_max_rpow (show 0<p-1 by linarith)]
  field_simp

theorem deriv_powerSource {p:ℝ} (hp:1<p) (z:ℝ) :
    deriv (powerSource p) z=(max (1+z/p) 0)^(p-1) :=
  (powerSource_hasDerivAt hp z).deriv

/-- The literal physical positive-part power equals the normalized source. -/
theorem scaled_cell_power {p B:ℝ} (hp:0<p) (hB:0<B) (z:ℝ) :
    (max ((B/p)*(p+z)) 0)^p=B^p*powerSource p z := by
  have he:(B/p)*(p+z)=B*(1+z/p):=by field_simp
  rw [he,←mul_zero B,←mul_max_of_nonneg _ _ hB.le,Real.mul_rpow hB.le (le_max_right _ _)]
  rfl

/-- The physical potential is the genuine normalized first derivative. -/
theorem scaled_cell_potential {p B:ℝ} (hp:1<p) (hB:0<B) (z:ℝ) :
    p*(max ((B/p)*(p+z)) 0)^(p-1)=
      (p/B)*B^p*deriv (powerSource p) z := by
  have hp0:0<p:=by linarith
  have he:(B/p)*(p+z)=B*(1+z/p):=by field_simp
  rw [he,←mul_zero B,←mul_max_of_nonneg _ _ hB.le,
    Real.mul_rpow hB.le (le_max_right _ _),Real.rpow_sub_one hB.ne',deriv_powerSource hp]
  ring

/-- Exact amplitude/scale factors in the original local source and potential,
with the explicitly defined amplitudes, rather than assumed prefactors. -/
theorem actual_physical_power_factors {p q:ℝ} (hp:1<p) (hq:1<q) (L z w:ℝ) :
    let A:=amplitudeU p q L
    let B:=amplitudeV p q L
    let δ:=Real.exp (-L)
    (max ((B/p)*(p+z)) 0)^p=(A/(q*δ^2))*powerSource p z ∧
    (max ((A/q)*(q+w)) 0)^q=(B/(p*δ^2))*powerSource q w ∧
    δ^2*(p*(max ((B/p)*(p+z)) 0)^(p-1))=
      (p*A/(q*B))*deriv (powerSource p) z ∧
    δ^2*(q*(max ((A/q)*(q+w)) 0)^(q-1))=
      (q*B/(p*A))*deriv (powerSource q) w := by
  dsimp only
  obtain ⟨hA,hB,hbalU,hbalV⟩:=actual_amplitude_balances hp hq L
  have hp0:0<p:=by linarith
  have hq0:0<q:=by linarith
  have hδ:Real.exp (-L)≠0:=Real.exp_ne_zero _
  have heB:(amplitudeV p q L)^p=amplitudeU p q L/(q*(Real.exp (-L))^2):=by
    apply (eq_div_iff (mul_ne_zero hq0.ne' (pow_ne_zero 2 hδ))).mpr
    have hh:=(div_eq_iff hA.ne').mp hbalU
    nlinarith
  have heA:(amplitudeU p q L)^q=amplitudeV p q L/(p*(Real.exp (-L))^2):=by
    apply (eq_div_iff (mul_ne_zero hp0.ne' (pow_ne_zero 2 hδ))).mpr
    have hh:=(div_eq_iff hB.ne').mp hbalV
    nlinarith
  refine ⟨?_,?_,?_,?_⟩
  · rw [scaled_cell_power hp0 hB,heB]
  · rw [scaled_cell_power hq0 hA,heA]
  · rw [scaled_cell_potential hp hB,heB]
    field_simp
  · rw [scaled_cell_potential hq hA,heA]
    field_simp

end RadialPower.Residual

