import LeastEnergyActualBudget

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarPDE.LeastEnergy
open GreenQuotient Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

theorem minimum_log_rate_tendsto_zero {ι : Type*} {l : Filter ι} {p q : ι → ℝ}
    (hp : Tendsto p l atTop) (hq : Tendsto q l atTop) :
    Tendsto (fun n => Real.log (min (p n) (q n))/(min (p n) (q n))) l (𝓝 0) := by
  have hm : Tendsto (fun n => min (p n) (q n)) l atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hp.eventually (eventually_ge_atTop b),hq.eventually (eventually_ge_atTop b)] with n hn hn'
    exact le_min hn hn'
  have hh := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hm
  simpa only [pow_one,one_mul,add_zero,Function.comp_def] using hh

/-- The actual quotient value has the sharp energy limit on every exponent
path. This is independent of the separate attainment theorem. -/
theorem actual_quotient_energy_tendsto (D : Domain)
    (hg : ∀x∈frontier D.region, C4GraphBoundaryAt D.region x)
    {ι : Type*} {l : Filter ι} {p q : ι → ℝ}
    (hp : ∀n, 2 ≤ p n) (hq : ∀n, 2 ≤ q n)
    (hpt : Tendsto p l atTop) (hqt : Tendsto q l atTop) :
    Tendsto (fun n => (2*p n*q n/(p n+q n))*quotientEnergy D hg (p n) (q n) (hp n) (hq n))
      l (𝓝 (8*Real.pi*Real.exp 1)) := by
  obtain ⟨C,_hC,hbudget⟩ := actual_quotient_energy_value_budget D hg
  have hr := minimum_log_rate_tendsto_zero hpt hqt
  have hmajor : Tendsto (fun n => C*Real.log (min (p n) (q n))/(min (p n) (q n))) l (𝓝 0) := by
    simpa only [mul_zero,mul_div_assoc] using tendsto_const_nhds.mul hr
  have he : Tendsto (fun n => (2*p n*q n/(p n+q n))*quotientEnergy D hg (p n) (q n) (hp n) (hq n)-8*Real.pi*Real.exp 1)
      l (𝓝 0) := by
    apply squeeze_zero_norm' _ hmajor
    exact Eventually.of_forall (fun n => by simpa only [Real.norm_eq_abs] using hbudget (p n) (q n) (hp n) (hq n))
  have hh := he.add_const (8*Real.pi*Real.exp 1)
  simpa only [sub_add_cancel,zero_add] using hh

/-- Extended-real liminf faithfully covers arbitrary positive solutions,
including paths whose energy is unbounded above. -/
theorem all_positive_energy_liminf (D : Domain)
    (hg : ∀x∈frontier D.region, C4GraphBoundaryAt D.region x)
    {ι : Type*} {l : Filter ι} [NeBot l] {p q : ι → ℝ}
    (hp : ∀n, 2 ≤ p n) (hq : ∀n, 2 ≤ q n)
    (hpt : Tendsto p l atTop) (hqt : Tendsto q l atTop)
    (u : ∀n, Solution D (p n) (q n)) :
    ((8*Real.pi*Real.exp 1 : ℝ) : EReal) ≤
      liminf (fun n => (((2*p n*q n/(p n+q n))*solutionEnergy (u n) : ℝ) : EReal)) l := by
  have hbase := EReal.tendsto_coe.mpr (actual_quotient_energy_tendsto D hg hp hq hpt hqt)
  rw [← hbase.liminf_eq]
  have he : ∀ᶠ n in l,
      (((2*p n*q n/(p n+q n))*quotientEnergy D hg (p n) (q n) (hp n) (hq n) : ℝ) : EReal) ≤
        (((2*p n*q n/(p n+q n))*solutionEnergy (u n) : ℝ) : EReal) := by
    apply Eventually.of_forall
    intro n
    exact_mod_cast mul_le_mul_of_nonneg_left (positive_solution_energy_lower D hg (hp n) (hq n) (u n))
      (harmonic_exponent_normalization (hp n) (hq n)).1.le
  exact liminf_le_liminf he

theorem minimum_le_harmonic_exponent {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    min p q ≤ 2*p*q/(p+q) := by
  have hs : 0 < p+q := by linarith
  apply (le_div_iff₀ hs).mpr
  rcases le_total p q with hh|hh
  · rw [min_eq_left hh]
    nlinarith [mul_nonneg (by linarith : 0 ≤ p) (sub_nonneg.mpr hh)]
  · rw [min_eq_right hh]
    nlinarith [mul_nonneg (by linarith : 0 ≤ q) (sub_nonneg.mpr hh)]

theorem actual_quotient_minimum_energy_bound (D : Domain)
    (hg : ∀x∈frontier D.region, C4GraphBoundaryAt D.region x) :
    ∃C : ℝ, 0 < C ∧ ∀p q : ℝ, ∀hp : 2 ≤ p, ∀hq : 2 ≤ q,
      (min p q)*quotientEnergy D hg p q hp hq ≤ C := by
  obtain ⟨C,hC,hbudget⟩ := actual_quotient_energy_value_budget D hg
  refine ⟨8*Real.pi*Real.exp 1+C,by positivity,?_⟩
  intro p q hp hq
  have hr := (log_minimum_rate_bounds (le_min hp hq)).2
  have hb := (abs_le.mp (hbudget p q hp hq)).2
  have hCupper : C*Real.log (min p q)/(min p q) ≤ C := by
    simpa only [mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left hr hC.le
  have hmono := mul_le_mul_of_nonneg_right (minimum_le_harmonic_exponent hp hq)
    (Real.rpow_nonneg (by
      obtain ⟨_C0,_hC0,hpos,_⟩ := original_green_quotient_quantitative D hg
      exact (hpos p q hp hq).1.le) (1/(1-(1/(p+1)+1/(q+1)))))
  change (min p q)*quotientEnergy D hg p q hp hq ≤ (2*p*q/(p+q))*quotientEnergy D hg p q hp hq at hmono
  linarith

end PlanarPDE.LeastEnergy
