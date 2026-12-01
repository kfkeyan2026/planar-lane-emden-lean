import PDEEnergyScalarBudget

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.EnergyGrowth

theorem mass_logplus_inverse_le_one {m : ℝ} (hm : 0 < m) :
    m*max (Real.log (1/m)) 0 ≤ 1 := by
  by_cases h : Real.log (1/m) ≤ 0
  · rw [max_eq_right h, mul_zero]
    norm_num
  rw [max_eq_left (le_of_lt (lt_of_not_ge h))]
  have hh := mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity : 0 ≤ 1/m)) hm.le
  simpa only [mul_one_div_cancel hm.ne'] using hh

theorem potential_to_peak_log_budget {M N m p q A C : ℝ}
    (hM : 0 < M) (hm : 0 < m) (hp : 2 ≤ p) (hq : 0 ≤ q)
    (_hA : 0 ≤ A) (hC : 0 ≤ C) (hmA : m ≤ A/p)
    (hpot : N ≤ C*Real.exp 1*m*
      (2+max (Real.log (M^q)) 0+max (Real.log (1/m)) 0)) :
    N ≤ (C*Real.exp 1*A)*(q/p)*max (Real.log M) 0 + C*Real.exp 1*(A+1) := by
  have hp0 : 0 < p := by linarith
  have he : max (Real.log (M^q)) 0 = q*max (Real.log M) 0 := by
    rw [Real.log_rpow hM, mul_max_of_nonneg _ _ hq, mul_zero]
  rw [he] at hpot
  have hmp : m*p ≤ A := (le_div_iff₀ hp0).mp hmA
  have h2m : 2*m ≤ A := by nlinarith
  have hmlog := mass_logplus_inverse_le_one hm
  have hlead : m*q*max (Real.log M) 0 ≤ (A/p)*q*max (Real.log M) 0 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmA hq) (le_max_right _ _)
  have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h2m hlead) hmlog)
    (mul_nonneg hC (Real.exp_pos 1).le)
  calc
    N ≤ _ := hpot
    _ = C*Real.exp 1*(2*m+m*q*max (Real.log M) 0+m*max (Real.log (1/m)) 0) := by ring
    _ ≤ _ := hh
    _ = _ := by ring

theorem ordered_logplus_peak_bound {p q M N : ℝ}
    (hp : 2 ≤ p) (hpq : p ≤ q)
    (hbalance : (q+1)*Real.log M-(p+1)*Real.log N ≤ Real.log ((q+1)/(p+1))) :
    max (Real.log M) 0 ≤
      ((p+1)/(q+1))*max (Real.log N) 0 + Real.log ((q+1)/(p+1))/(q+1) := by
  have hp1 : 0 < p+1 := by linarith
  have hq1 : 0 < q+1 := by linarith
  have hlr : 0 ≤ Real.log ((q+1)/(p+1)) :=
    Real.log_nonneg ((one_le_div hp1).mpr (by linarith))
  apply max_le
  · apply (le_of_mul_le_mul_right ?_ hq1)
    have hn := mul_le_mul_of_nonneg_left (le_max_left (Real.log N) 0) hp1.le
    field_simp
    nlinarith only [hbalance,hn]
  · positivity

/-- Closing the true PDE logarithmic comparison yields the asymmetric
maximum growth rate, with the constant chosen before both exponents. -/
theorem maximum_growth_scalar {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q M N : ℝ,
      2 ≤ p → p ≤ q → 0 < N →
      ((q+1)*Real.log M-(p+1)*Real.log N ≤ Real.log ((q+1)/(p+1))) →
      N ≤ A*(q/p)*max (Real.log M) 0+B →
      N ≤ C*(1+Real.log ((q+1)/(p+1))/p) := by
  obtain ⟨C,hC,hbudget⟩ := logarithmic_height_budget (by positivity : 0 ≤ 2*A)
    (add_nonneg hA hB)
  refine ⟨C,hC,?_⟩
  intro p q M N hp hpq hN hbalance hNbound
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q+1 := by linarith
  have hlr : 0 ≤ Real.log ((q+1)/(p+1)) :=
    Real.log_nonneg ((one_le_div (by linarith : 0 < p+1)).mpr (by linarith))
  have hlog := ordered_logplus_peak_bound hp hpq hbalance
  have hratio : (q/p)*((p+1)/(q+1)) ≤ 2 := by
    rw [← mul_div_mul_comm]
    apply (div_le_iff₀ (mul_pos hp0 hq1)).mpr
    nlinarith
  have hrat : q/(q+1) ≤ 1 := (div_le_one hq1).mpr (by linarith)
  have hfirst := mul_le_mul_of_nonneg_right hratio (mul_nonneg hA (le_max_right (Real.log N) 0))
  have hsecond := mul_le_mul_of_nonneg_right hrat
    (mul_nonneg hA (div_nonneg hlr hp0.le))
  have hh := mul_le_mul_of_nonneg_left hlog (mul_nonneg hA (div_nonneg hq0.le hp0.le))
  have hh' : A*(q/p)*max (Real.log M) 0 ≤
      2*A*max (Real.log N) 0+A*(Real.log ((q+1)/(p+1))/p) := by
    calc
      _ ≤ _ := hh
      _ = ((q/p)*((p+1)/(q+1)))*(A*max (Real.log N) 0)+
        (q/(q+1))*(A*(Real.log ((q+1)/(p+1))/p)) := by ring
      _ ≤ 2*(A*max (Real.log N) 0)+1*(A*(Real.log ((q+1)/(p+1))/p)) :=
        add_le_add hfirst hsecond
      _ = _ := by ring
  have hN' : N ≤ (2*A)*max (Real.log N) 0 + (A+B)*(1+Real.log ((q+1)/(p+1))/p) := by
    have hcross : 0 ≤ B*(Real.log ((q+1)/(p+1))/p) := by positivity
    nlinarith only [hNbound,hh',hcross,hA]
  exact hbudget N (Real.log ((q+1)/(p+1))/p) hN (by positivity) hN'

/-- The growth budget still forces the first peak to the endpoint value:
its logarithmic upper bound depends only on the shifted exponent ratio. -/
theorem first_peak_log_upper_from_growth {p q M N C : ℝ}
    (hp : 2 ≤ p) (hpq : p ≤ q) (hN : 0 < N) (hC : 1 ≤ C)
    (hbalance : (q+1)*Real.log M-(p+1)*Real.log N ≤ Real.log ((q+1)/(p+1)))
    (hNgrowth : N ≤ C*(1+Real.log ((q+1)/(p+1))/p)) :
    Real.log M ≤
      (Real.log C+2*Real.log ((q+1)/(p+1)))/((q+1)/(p+1)) := by
  let r := (q+1)/(p+1)
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p+1 := by linarith
  have hr1 : 1 ≤ r := (one_le_div hp1).mpr (by linarith)
  have hr0 : 0 < r := by linarith
  have hlr : 0 ≤ Real.log r := Real.log_nonneg hr1
  have hlr1 : Real.log r ≤ r-1 := Real.log_le_sub_one_of_pos hr0
  have hfrac : Real.log r/p ≤ Real.log r := by
    apply (div_le_iff₀ hp0).mpr
    nlinarith
  have hNC : N ≤ C*r := hNgrowth.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hlogN : Real.log N ≤ Real.log C+Real.log r := by
    have hh := Real.log_le_log hN hNC
    rwa [Real.log_mul (by linarith : C ≠ 0) hr0.ne'] at hh
  apply (le_div_iff₀ hr0).mpr
  have hbalance' : r*Real.log M-Real.log N ≤ Real.log r/(p+1) := by
    apply (le_div_iff₀ hp1).mpr
    dsimp [r]
    field_simp
    nlinarith only [hbalance]
  have hfrac' : Real.log r/(p+1) ≤ Real.log r := by
    apply (div_le_iff₀ hp1).mpr
    nlinarith
  nlinarith only [hbalance',hfrac',hlogN]

end PlanarPDE.EnergyGrowth
