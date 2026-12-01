import PeakLemma
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.EnergyGrowth

theorem fractional_power_le_max {x a:ℝ} (hx:0 ≤ x) (ha:0 ≤ a) (ha1:a ≤ 1) :
    x^a ≤ max x 1 := by
  rcases le_total x 1 with h|h
  · exact (Real.rpow_le_one hx h ha).trans (le_max_right _ _)
  · exact (Real.rpow_le_self_of_one_le h ha1).trans (le_max_left _ _)

/-- The varying energy exponents have a common budget when q is at least p.
No large-exponent limit or bounded ratio is assumed. -/
theorem fractional_energy_mass_budget {p q E0 V:ℝ}
    (hp:2 ≤ p) (hpq:p ≤ q) (hE:0 < E0) (hV:0 ≤ V) :
    V^(1/(q+1))*(E0/p)^(q/(q+1)) ≤ 
      (max V 1*max E0 1*Real.exp 1)/p := by
  have hp0:0 < p:=by linarith
  have hq0:0 < q:=by linarith
  have hq1:0 < q+1:=by positivity
  have ha:0 ≤ q/(q+1):=by positivity
  have ha1:q/(q+1) ≤ 1:=(div_le_one hq1).mpr (by linarith)
  have hb:0 ≤ 1/(q+1):=by positivity
  have hb1:1/(q+1) ≤ 1:=(div_le_one hq1).mpr (by linarith)
  have hexp:q/(q+1)+1/(q+1)=1:=by field_simp
  have hpower:p^(1/(q+1)) ≤ Real.exp 1:=by
    rw [Real.rpow_def_of_pos hp0]
    apply Real.exp_le_exp.mpr
    have hlog:Real.log p ≤ q+1:=(Real.log_le_self hp0.le).trans (by linarith)
    simpa only [mul_one_div] using (div_le_one hq1).mpr hlog
  have hid:p*(E0/p)^(q/(q+1))=E0^(q/(q+1))*p^(1/(q+1)):=by
    rw [Real.div_rpow hE.le hp0.le]
    have heq:p=p^(q/(q+1))*p^(1/(q+1)):=by
      rw [←Real.rpow_add hp0,hexp,Real.rpow_one]
    calc
      p*(E0^(q/(q+1))/p^(q/(q+1)))=
        (p^(q/(q+1))*p^(1/(q+1)))*(E0^(q/(q+1))/p^(q/(q+1))):=by rw [←heq]
      _=_:=by field_simp
  apply (le_div_iff₀ hp0).mpr
  calc
    _=V^(1/(q+1))*(E0^(q/(q+1))*p^(1/(q+1))):=by rw [←hid]; ring
    _ ≤ max V 1*(max E0 1*Real.exp 1):=
      mul_le_mul (fractional_power_le_max hV hb hb1)
        (mul_le_mul (fractional_power_le_max hE.le ha ha1) hpower
          (Real.rpow_nonneg hp0.le _) (le_trans hE.le (le_max_left _ _)))
        (by positivity) (by positivity)
    _=_:=by ring

theorem holder_peak_energy_budget {p E0:ℝ} (hp:2 ≤ p) (hE:0 < E0) :
    (p+1)*(E0/p)^(p/(p+1)) ≤ 2*max E0 1*Real.exp 1 := by
  have hp0:0 < p:=by linarith
  have hm:=fractional_energy_mass_budget hp le_rfl hE (show (0:ℝ) ≤ 1 by norm_num)
  simp only [Real.one_rpow,one_mul,max_self] at hm
  have hm':p*(E0/p)^(p/(p+1)) ≤ max E0 1*Real.exp 1:=by
    simpa only [mul_comm] using (le_div_iff₀ hp0).mp hm
  have hb:(p+1)*(E0/p)^(p/(p+1)) ≤ 2*p*(E0/p)^(p/(p+1)):=
    mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by positivity) _)
  nlinarith only [hb,hm']

/-- Choosing the Holder exponent from the actual mass-to-height ratio
produces the logarithmic potential budget without an entropy hypothesis. -/
theorem optimized_holder_mass_ratio {m L:ℝ} (hm:0 < m) (hL:0 < L) :
    let s:=2+max (Real.log (L/m)) 0
    2 ≤ s ∧ (L/m)^(1/s) ≤ Real.exp 1 ∧
      s ≤ 2+max (Real.log L) 0+max (Real.log (1/m)) 0 := by
  intro s
  have hs:0 < s:=by dsimp [s]; positivity
  refine ⟨by dsimp [s]; linarith [le_max_right (Real.log (L/m)) 0],?_,?_⟩
  · rw [Real.rpow_def_of_pos (div_pos hL hm)]
    apply Real.exp_le_exp.mpr
    have hh:Real.log (L/m) ≤ s:=by
      have hh:=le_max_left (Real.log (L/m)) 0
      dsimp [s]
      linarith
    simpa only [mul_one_div] using (div_le_one hs).mpr hh
  · have he:Real.log (L/m)=Real.log L+Real.log (1/m):=by
      rw [Real.log_div hL.ne' hm.ne',one_div,Real.log_inv]
      rfl
    have hmax:max (Real.log (L/m)) 0 ≤ max (Real.log L) 0+max (Real.log (1/m)) 0:=by
      apply max_le
      · rw [he]
        exact add_le_add (le_max_left _ _) (le_max_left _ _)
      · positivity
    dsimp [s]
    linarith

theorem logplus_absorption {A t:ℝ} (hA:0 ≤ A) (ht:0 < t) :
    A*max (Real.log t) 0 ≤ t/2+A*Real.log (2*A+1) := by
  have hc:0 < 2*A+1:=by positivity
  have hlogc:0 ≤ Real.log (2*A+1):=Real.log_nonneg (by linarith)
  by_cases hlog:Real.log t ≤ 0
  · rw [max_eq_right hlog]
    simp only [mul_zero]
    positivity
  have hlt:Real.log t ≤ t/(2*A+1)+Real.log (2*A+1):=by
    have h:=Real.log_le_self (div_pos ht hc).le
    rw [Real.log_div ht.ne' hc.ne'] at h
    linarith
  have hfrac:A*(t/(2*A+1)) ≤ t/2:=by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    rw [mul_assoc,div_mul_eq_mul_div,←mul_div_assoc]
    apply (div_le_iff₀ hc).mpr
    nlinarith
  rw [max_eq_left (le_of_lt (lt_of_not_ge hlog))]
  have hh:=mul_le_mul_of_nonneg_left hlt hA
  nlinarith only [hh,hfrac]

/-- The implicit logarithmic height inequality closes with one constant,
uniform over all nonnegative ratio-error budgets. -/
theorem logarithmic_height_budget {A B:ℝ} (hA:0 ≤ A) (hB:0 ≤ B) :
    ∃C:ℝ,0 < C ∧ ∀t x:ℝ,0 < t→0 ≤ x→
      t ≤ A*max (Real.log t) 0+B*(1+x)→t ≤ C*(1+x) := by
  let C:=2*(B+A*Real.log (2*A+1)+1)
  have hlog:0 ≤ Real.log (2*A+1):=Real.log_nonneg (by linarith)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro t x ht hx h
  have ha:=logplus_absorption hA ht
  have hmul:0 ≤ (A*Real.log (2*A+1)+1)*x:=by positivity
  dsimp [C]
  nlinarith

end PlanarPDE.EnergyGrowth
