import AllPathSourceRobinHolder
import CommonConcentrationNearEquality

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.AllPathSourceRobin
open EnergyGrowth CommonConcentration LeastEnergy.Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

theorem smaller_exponent_log_tendsto_zero {I : Type*} {l : Filter I}
    {t σ E : I → ℝ} (ht : ∀ n, 0 ≤ t n) (htσ : ∀ n, t n ≤ σ n)
    (hσlog : Tendsto (fun n => σ n*Real.log (E n)) l (𝓝 0)) :
    Tendsto (fun n => t n*Real.log (E n)) l (𝓝 0) := by
  apply squeeze_zero_norm _ (by simpa only [norm_zero] using hσlog.norm)
  intro n
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,
    abs_of_nonneg (ht n),abs_of_nonneg ((ht n).trans (htσ n))]
  exact mul_le_mul_of_nonneg_right (htσ n) (abs_nonneg _)

/-- The precise Holder upper factor tends to one along arbitrary exponent
paths. This uses the proved energy/sigma limit, not bounded exponent ratios. -/
theorem energy_holder_factor_tendsto_one {I : Type*} {l : Filter I}
    {p q E : I → ℝ} {V : ℝ} (hV : 0 < V)
    (hp : ∀ n, 2 ≤ p n) (hq : ∀ n, 2 ≤ q n)
    (hpt : Tendsto p l atTop) (hqt : Tendsto q l atTop)
    (hE : ∀ n, 0 < E n)
    (hEt : Tendsto (fun n => (2*p n*q n/(p n+q n))*E n)
      l (𝓝 (8*Real.pi*Real.exp 1))) :
    Tendsto (fun n => (V/E n)^(1/(p n+1))) l (𝓝 1) := by
  let σ := fun n => 1/(p n+1)+1/(q n+1)
  have hσ (n : I) : 0 < σ n := (GreenQuotient.exponent_sigma_bounds (hp n) (hq n)).1
  have hσt := GreenQuotient.exponent_sigma_tendsto_zero hpt hqt
  have hratio := energy_sigma_ratio_limit hp hq hpt hqt hEt
  have hlog := (scaled_energy_power_limit
    (by positivity : 0 < 4*Real.pi*Real.exp 1) hσ hE hσt hratio).1
  have ht : Tendsto (fun n => 1/(p n+1)) l (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using
      tendsto_inv_atTop_zero.comp (hpt.atTop_add tendsto_const_nhds)
  have hsmall : Tendsto (fun n => (1/(p n+1))*Real.log (E n)) l (𝓝 0) :=
    smaller_exponent_log_tendsto_zero (fun n => by have := hp n; positivity)
      (fun n => by dsimp only [σ]; have hn := hq n; linarith [one_div_pos.mpr (show 0 < q n+1 by linarith)]) hlog
  have hdiff : Tendsto (fun n => (1/(p n+1))*Real.log V-(1/(p n+1))*Real.log (E n)) l (𝓝 0) := by
    simpa only [zero_mul,sub_zero] using (ht.mul_const (Real.log V)).sub hsmall
  have hexp := (Real.continuous_exp.tendsto 0).comp hdiff
  simp only [Real.exp_zero] at hexp
  apply hexp.congr
  intro n
  dsimp only [Function.comp_def]
  rw [Real.rpow_def_of_pos (div_pos hV (hE n)),Real.log_div hV.ne' (hE n).ne']
  congr 1
  ring

/-- Same-function source/energy comparison from actual Holder. -/
theorem domain_source_le_energy_factor (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀ x ∈ D.region, 0 < w x)
    {b : ℝ} (hb : 0 < b) :
    let E := ∫ x in D.region, (w x)^(b+1)
    (∫ x in D.region, (w x)^b) ≤ E*(max (volume.real D.region) 1/E)^(1/(b+1)) := by
  dsimp only
  have hE := positive_domain_power_integral D (by linarith : 0 < b+1) hw hpos
  have hV : 0 < max (volume.real D.region) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hh := domain_power_local_holder D hw hpos hb D.isOpen.measurableSet Subset.rfl
  convert! hh using 1
  rw [Real.div_rpow hV.le hE.le]
  have ha : b/(b+1) = 1-1/(b+1) := by field_simp; ring
  rw [ha,Real.rpow_sub hE,Real.rpow_one]
  ring

/-- Actual nonlinear source upper budgets with the original common energy. -/
theorem actual_source_upper_factors (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q) (Z : Solution D p q) :
    let E := solutionEnergy Z
    (∫ x in D.region, (Z.v x)^p) ≤ E*(max (volume.real D.region) 1/E)^(1/(p+1)) ∧
    (∫ x in D.region, (Z.u x)^q) ≤ E*(max (volume.real D.region) 1/E)^(1/(q+1)) := by
  dsimp only
  obtain ⟨_,_,_,hEV,hVU⟩ := classical_solution_energy_identity D hg
    (by linarith : 1 < p) (by linarith : 1 < q) Z
  have hV := domain_source_le_energy_factor D Z.continuous_v Z.positive_v (by linarith : 0 < p)
  have hU := domain_source_le_energy_factor D Z.continuous_u Z.positive_u (by linarith : 0 < q)
  rw [← hEV] at hV
  rw [← hVU,← hEV] at hU
  exact ⟨hV,hU⟩

end PlanarPDE.AllPathSourceRobin
