import EnergyBoundarySourceBudget

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PlanarPDE.EnergyBoundary

/-- The two actual physical sources have the original sharp asymptotic
energy budget without any restriction on the exponent ratio. -/
theorem actual_energy_bound_source_limits (D : Domain)
    (p q : ℕ→ℝ) (hp : ∀n,2≤p n) (hq : ∀n,2≤q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {C : ℝ} (hC : 0<C)
    (hEu : ∀n,(2*p n*q n/(p n+q n))*(∫x in D.region,((Z n).u x)^(q n+1))≤C)
    (hEv : ∀n,(2*p n*q n/(p n+q n))*(∫x in D.region,((Z n).v x)^(p n+1))≤C) :
    ∀ε>0,∀ᶠ n in atTop,
      (2*p n*q n/(p n+q n))*(∫x in D.region,((Z n).v x)^(p n))≤C+ε ∧
      (2*p n*q n/(p n+q n))*(∫x in D.region,((Z n).u x)^(q n))≤C+ε := by
  let V := max (volume.real D.region) 1
  have hV : 0<V := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hpu n : 0<p n := by linarith [hp n]
  have hqu n : 0<q n := by linarith [hq n]
  have hbp := source_budget_tendsto hpu hpt hC hV
  have hbq := source_budget_tendsto hqu hqt hC hV
  intro ε hε
  filter_upwards [hbp.eventually (Iio_mem_nhds (by linarith : C<C+ε)),
    hbq.eventually (Iio_mem_nhds (by linarith : C<C+ε))] with n hn hm
  have hpn := hpu n
  have hqn := hqu n
  have hP : 0<2*p n*q n/(p n+q n) := by positivity
  have hpp : 2*p n*q n/(p n+q n) ≤ 2*(p n+1) := by
    apply (div_le_iff₀ (by positivity : 0<p n+q n)).mpr
    have := mul_nonneg (hpu n).le (hpu n).le
    nlinarith [hpu n,hqu n]
  have hpq : 2*p n*q n/(p n+q n) ≤ 2*(q n+1) := by
    apply (div_le_iff₀ (by positivity : 0<p n+q n)).mpr
    have := mul_nonneg (hqu n).le (hqu n).le
    nlinarith [hpu n,hqu n]
  exact ⟨(actual_domain_source_budget D (Z n).continuous_v (Z n).positive_v
      (hpu n) hP hC hpp (hEv n)).trans hn.le,
    (actual_domain_source_budget D (Z n).continuous_u (Z n).positive_u
      (hqu n) hP hC hpq (hEu n)).trans hm.le⟩

theorem relative_average_tendsto_zero {P A w : ℕ→ℝ} {K : ℝ}
    (hA : ∀n,0<A n)
    (hzero : ∀ᶠ n in atTop,0≤w n)
    (hbound : ∀ᶠ n in atTop,w n≤K/P n)
    (hPA : Tendsto (fun n=>P n*A n) atTop atTop) :
    Tendsto (fun n=>w n/A n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n=>K/(P n*A n)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hPA).const_mul K
  apply squeeze_zero' _ _ ht
  · filter_upwards [hzero] with n hn
    exact div_nonneg hn (hA n).le
  · filter_upwards [hbound] with n hn
    calc
      w n/A n ≤ (K/P n)/A n := div_le_div_of_nonneg_right hn (hA n).le
      _ = K/(P n*A n) := by rw [div_div]

end PlanarPDE.EnergyBoundary
