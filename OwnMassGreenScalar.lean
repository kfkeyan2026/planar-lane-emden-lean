import PDEEnergyScalarBudget

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Filter
open scoped Topology

namespace PlanarPDE.OwnMassGreen

open EnergyGrowth

theorem localized_holder_energy_budget {p E theta A : ℝ}
    (hp : 2 ≤ p) (hE : 0 ≤ E) (hA : 0 < A) (hEA : E ≤ A / p)
    (htheta : 0 ≤ theta) (htheta1 : theta ≤ 1) :
    (p + 1) * (E * theta) ^ (p / (p + 1)) ≤
      (2 * max A 1 * Real.exp 1) * theta ^ ((1 : ℝ) / 2) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p + 1 := by linarith
  have ha : 0 ≤ p / (p + 1) := by positivity
  have hhalf : (1 : ℝ) / 2 ≤ p / (p + 1) := by
    apply (le_div_iff₀ hp1).mpr
    linarith
  have htheta_power :
      theta ^ (p / (p + 1)) ≤ theta ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge' htheta htheta1 (by norm_num) hhalf
  have henergy :
      (p + 1) * E ^ (p / (p + 1)) ≤
        2 * max A 1 * Real.exp 1 := by
    calc
      (p + 1) * E ^ (p / (p + 1)) ≤
          (p + 1) * (A / p) ^ (p / (p + 1)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hE hEA ha) hp1.le
      _ ≤ 2 * max A 1 * Real.exp 1 :=
        holder_peak_energy_budget hp hA
  have hconstant : 0 ≤ 2 * max A 1 * Real.exp 1 := by
    have hm : 0 ≤ max A 1 := le_trans (by norm_num) (le_max_right A 1)
    positivity
  calc
    (p + 1) * (E * theta) ^ (p / (p + 1)) =
        ((p + 1) * E ^ (p / (p + 1))) *
          theta ^ (p / (p + 1)) := by
      rw [Real.mul_rpow hE htheta]
      ring
    _ ≤ (2 * max A 1 * Real.exp 1) * theta ^ (p / (p + 1)) :=
      mul_le_mul_of_nonneg_right henergy (Real.rpow_nonneg htheta _)
    _ ≤ (2 * max A 1 * Real.exp 1) * theta ^ ((1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left htheta_power hconstant

theorem half_power_div_energy_bound {p q E c : ℝ}
    (hp : 2 ≤ p) (hpq : p ≤ q) (hc : 0 < c) (hE : c / p ≤ E) :
    (1 / 2 : ℝ) ^ q / E ≤ p * (1 / 2 : ℝ) ^ p / c := by
  have hp0 : 0 < p := by linarith
  have hcp : 0 < c / p := div_pos hc hp0
  have hE0 : 0 < E := hcp.trans_le hE
  have hpower : (1 / 2 : ℝ) ^ q ≤ (1 / 2 : ℝ) ^ p :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hpq
  have hn : 0 ≤ (1 / 2 : ℝ) ^ q :=
    Real.rpow_nonneg (by norm_num) _
  calc
    (1 / 2 : ℝ) ^ q / E ≤ (1 / 2 : ℝ) ^ q / (c / p) :=
      (div_le_div_iff₀ hE0 hcp).mpr
        (mul_le_mul_of_nonneg_left hE hn)
    _ = p * (1 / 2 : ℝ) ^ q / c := by
      field_simp
    _ ≤ p * (1 / 2 : ℝ) ^ p / c :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpower hp0.le) hc.le

theorem half_power_div_energy_tendsto {p q E : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hpt : Tendsto p atTop atTop)
    (hbudget : ∀ᶠ n in atTop, 2 ≤ p n ∧ p n ≤ q n ∧ c / p n ≤ E n) :
    Tendsto (fun n => (1 / 2 : ℝ) ^ (q n) / E n) atTop (𝓝 0) := by
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log (2 : ℝ) := by
    have hh : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [hh, Real.log_inv]
  have hraw :
      Tendsto
        (fun n => (p n) ^ (1 : ℝ) * Real.exp (-Real.log 2 * p n))
        atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      1 (Real.log 2) (Real.log_pos (by norm_num))).comp hpt
  have hdecay :
      Tendsto (fun n => p n * (1 / 2 : ℝ) ^ (p n)) atTop (𝓝 0) := by
    simpa only [
      Real.rpow_one,
      Real.rpow_def_of_pos (show 0 < (1 / 2 : ℝ) by norm_num),
      hlog
    ] using hraw
  have hupper_limit :
      Tendsto (fun n => p n * (1 / 2 : ℝ) ^ (p n) / c)
        atTop (𝓝 0) := by
    simpa only [zero_div] using hdecay.div_const c
  have hnonneg :
      ∀ᶠ n in atTop, 0 ≤ (1 / 2 : ℝ) ^ (q n) / E n := by
    filter_upwards [hbudget] with n hn
    have hp0 : 0 < p n := by linarith [hn.1]
    have hE0 : 0 < E n := (div_pos hc hp0).trans_le hn.2.2
    exact div_nonneg (Real.rpow_nonneg (by norm_num) _) hE0.le
  have hupper :
      ∀ᶠ n in atTop,
        (1 / 2 : ℝ) ^ (q n) / E n ≤
          p n * (1 / 2 : ℝ) ^ (p n) / c := by
    filter_upwards [hbudget] with n hn
    exact half_power_div_energy_bound hn.1 hn.2.1 hc hn.2.2
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hnonneg] with n hn
    exact ha.trans_le hn
  · intro a ha
    filter_upwards [hupper, (tendsto_order.mp hupper_limit).2 a ha] with n hn hna
    exact hn.trans_lt hna

end PlanarPDE.OwnMassGreen
