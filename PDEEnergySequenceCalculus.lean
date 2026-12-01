import PeakEndpointLimits

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarPDE.EnergyGrowth

theorem shifted_ratio_atTop {p q : ℕ → ℝ}
    (hp : Tendsto p atTop atTop)
    (hr : Tendsto (fun n => q n/p n) atTop atTop) :
    Tendsto (fun n => (q n+1)/(p n+1)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  let b := max a 0
  have hb : 0 ≤ b := le_max_right _ _
  filter_upwards [hp.eventually_ge_atTop 1,hr.eventually_ge_atTop (2*b)] with n hpn hqn
  have hp0 : 0 < p n := by linarith
  have hqbound : 2*b*p n ≤ q n := (le_div_iff₀ hp0).mp hqn
  apply (le_div_iff₀ (by linarith : 0 < p n+1)).mpr
  have hbp : b ≤ b*p n := by nlinarith
  have ha : a ≤ b := le_max_left _ _
  nlinarith

theorem logarithmic_ratio_upper_tendsto {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (C : ℝ) :
    Tendsto (fun n => (Real.log C+2*Real.log (r n))/r n) atTop (𝓝 0) := by
  have hl : Tendsto (fun n => Real.log (r n)/r n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hr
  have hc := hr.const_div_atTop (Real.log C)
  have hh := hc.add (hl.const_mul 2)
  simpa only [mul_zero,add_zero,add_div,mul_div_assoc] using hh

/-- A divergent actual larger peak forces the precise logarithmic ratio
budget to diverge, not merely to be unbounded along a subsequence. -/
theorem diverging_peak_forces_budget {N a : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ᶠ n in atTop, N n ≤ C*(1+a n)) (hN : Tendsto N atTop atTop) :
    Tendsto a atTop atTop := by
  apply tendsto_atTop.mpr
  intro R
  filter_upwards [hbound,hN.eventually_ge_atTop (C*(1+R))] with n hb hn
  nlinarith

theorem bounded_budget_bounds_peaks {M N a : ℕ → ℝ} {C A : ℝ}
    (hC : 0 ≤ C) (hM : ∀ n, M n ≤ C)
    (hN : ∀ n, N n ≤ C*(1+a n)) (ha : ∀ n, a n ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, M n ≤ B ∧ N n ≤ B := by
  refine ⟨max C (C*(1+A))+1,?_,?_⟩
  · have hh : 0 ≤ max C (C*(1+A)) := hC.trans (le_max_left _ _)
    linarith
  · intro n
    constructor
    · exact (hM n).trans ((le_max_left _ _).trans (by linarith))
    · have hh : N n ≤ C*(1+A) := (hN n).trans
        (mul_le_mul_of_nonneg_left (by linarith [ha n] : 1+a n ≤ 1+A) hC)
      exact hh.trans ((le_max_right _ _).trans (by linarith))

end PlanarPDE.EnergyGrowth
