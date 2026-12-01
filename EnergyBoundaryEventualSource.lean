import EnergyBoundaryActualSourceLimits

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PlanarPDE.EnergyBoundary

theorem source_budget_divergent_tendsto {b : ℕ → ℝ} {C V : ℝ}
    (hbt : Tendsto b atTop atTop) (hC : 0 < C) (hV : 0 < V) :
    Tendsto (fun n => sourceBudget C V (b n)) atTop (𝓝 C) := by
  have hm : Tendsto (fun n => max (b n) 2) atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_left (b n) 2) hbt
  have ht := source_budget_tendsto
    (fun n => lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_right (b n) 2)) hm hC hV
  apply ht.congr'
  filter_upwards [hbt.eventually_ge_atTop 2] with n hn
  rw [max_eq_left hn]

theorem actual_eventual_energy_source_limits (D : Domain)
    (p q : ℕ → ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n, Solution D (p n) (q n)) {C : ℝ} (hC : 0 < C)
    (hE : ∀ᶠ n in atTop,
      (2*p n*q n/(p n+q n))*(∫x in D.region,((Z n).u x)^(q n+1)) ≤ C ∧
      (2*p n*q n/(p n+q n))*(∫x in D.region,((Z n).v x)^(p n+1)) ≤ C) :
    ∀ε>0, ∀ᶠ n in atTop,
      (2*p n*q n/(p n+q n))*(∫x in D.region,((Z n).v x)^(p n)) ≤ C+ε ∧
      (2*p n*q n/(p n+q n))*(∫x in D.region,((Z n).u x)^(q n)) ≤ C+ε := by
  let V := max (volume.real D.region) 1
  have hV : 0 < V := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbp := source_budget_divergent_tendsto hpt hC hV
  have hbq := source_budget_divergent_tendsto hqt hC hV
  intro ε hε
  filter_upwards [hbp.eventually (Iio_mem_nhds (by linarith : C<C+ε)),
    hbq.eventually (Iio_mem_nhds (by linarith : C<C+ε)),hE,
    hpt.eventually_ge_atTop 2,hqt.eventually_ge_atTop 2] with n hn hm hEn hpn hqn
  have hp : 0 < p n := by linarith
  have hq : 0 < q n := by linarith
  have hP : 0 < 2*p n*q n/(p n+q n) := by positivity
  have hpp : 2*p n*q n/(p n+q n) ≤ 2*(p n+1) := by
    apply (div_le_iff₀ (by positivity : 0<p n+q n)).mpr
    nlinarith [sq_nonneg (p n)]
  have hpq : 2*p n*q n/(p n+q n) ≤ 2*(q n+1) := by
    apply (div_le_iff₀ (by positivity : 0<p n+q n)).mpr
    nlinarith [sq_nonneg (q n)]
  exact ⟨(actual_domain_source_budget D (Z n).continuous_v (Z n).positive_v
      hp hP hC hpp hEn.2).trans hn.le,
    (actual_domain_source_budget D (Z n).continuous_u (Z n).positive_u
      hq hP hC hpq hEn.1).trans hm.le⟩

end PlanarPDE.EnergyBoundary
