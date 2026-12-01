import AllPathSourceRobinUpperBudget
import AllPathSourceRobinProductBudget

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.AllPathSourceRobin
open EnergyGrowth CommonConcentration LeastEnergy.Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The actual two Holder budgets are eventually at most twice the common
energy, with no comparison hypothesis on the exponent paths. -/
theorem actual_source_eventual_upper (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    (p q : ℕ → ℝ) (hp : ∀ n, 2 ≤ p n) (hq : ∀ n, 2 ≤ q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    (hEt : Tendsto (fun n => (2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1))) :
    ∀ᶠ n in atTop,
      (∫ x in D.region,((Z n).v x)^(p n)) ≤ 2*solutionEnergy (Z n) ∧
      (∫ x in D.region,((Z n).u x)^(q n)) ≤ 2*solutionEnergy (Z n) := by
  let E := fun n => solutionEnergy (Z n)
  have hE (n : ℕ) : 0 < E n :=
    (actual_normalized_energy_source D hg (hp n) (hq n) (Z n)).1
  have hV : 0 < max (volume.real D.region) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hEpq : Tendsto (fun n => (2*q n*p n/(q n+p n))*E n)
      atTop (𝓝 (8*Real.pi*Real.exp 1)) := by
    convert! hEt using 1
    ext n
    rw [add_comm (q n) (p n)]
    ring
  have hfp := energy_holder_factor_tendsto_one hV hp hq hpt hqt hE hEt
  have hfq := energy_holder_factor_tendsto_one hV hq hp hqt hpt hE hEpq
  filter_upwards [hfp.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    hfq.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with n hnP hnQ
  have hs := actual_source_upper_factors D hg (hp n) (hq n) (Z n)
  constructor
  · exact hs.1.trans (by nlinarith [mul_le_mul_of_nonneg_left hnP.le (hE n).le])
  · exact hs.2.trans (by nlinarith [mul_le_mul_of_nonneg_left hnQ.le (hE n).le])

/-- Actual mass comparison after the genuine global Pohozaev/flux product
estimate is supplied. This intermediate theorem explicitly retains that
analytic input and does not replace its separate PDE proof. -/
theorem actual_source_mass_comparison_of_product (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    (p q : ℕ → ℝ) (hp : ∀ n, 2 ≤ p n) (hq : ∀ n, 2 ≤ q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    (hEt : Tendsto (fun n => (2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1)))
    {C : ℝ} (hC : 0 < C)
    (hproduct : ∀ᶠ n in atTop,
      (1/(p n+1)+1/(q n+1))*solutionEnergy (Z n) ≤
        C*(∫ x in D.region,((Z n).v x)^(p n))*(∫ x in D.region,((Z n).u x)^(q n))) :
    ∃ c > 0, ∀ᶠ n in atTop,
      c*solutionEnergy (Z n) ≤ (∫ x in D.region,((Z n).v x)^(p n)) ∧
      c*solutionEnergy (Z n) ≤ (∫ x in D.region,((Z n).u x)^(q n)) ∧
      (∫ x in D.region,((Z n).v x)^(p n)) ≤ 2*solutionEnergy (Z n) ∧
      (∫ x in D.region,((Z n).u x)^(q n)) ≤ 2*solutionEnergy (Z n) := by
  have hE (n : ℕ) : 0 < solutionEnergy (Z n) :=
    (actual_normalized_energy_source D hg (hp n) (hq n) (Z n)).1
  exact mass_comparison_of_product_bound
    (by positivity : 0 < 4*Real.pi*Real.exp 1) hC hE
    (fun n => (GreenQuotient.exponent_sigma_bounds (hp n) (hq n)).1)
    (fun n => (positive_domain_power_integral D (by linarith [hp n] : 0 < p n)
      (Z n).continuous_v (Z n).positive_v).le)
    (fun n => (positive_domain_power_integral D (by linarith [hq n] : 0 < q n)
      (Z n).continuous_u (Z n).positive_u).le)
    (energy_sigma_ratio_limit hp hq hpt hqt hEt)
    (actual_source_eventual_upper D hg p q hp hq hpt hqt Z hEt) hproduct

end PlanarPDE.AllPathSourceRobin
