import AllPathSourceRobinActualMass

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

/-- The finite initial segment of positive mass sequences is absorbed in
two fixed constants. This preserves the all-index quantifier of the source
mass comparison, even when the PDE asymptotic estimates are eventual. -/
theorem positive_mass_comparison_all_indices {E α β : ℕ → ℝ} {c C : ℝ}
    (hE : ∀ n, 0 < E n) (hα : ∀ n, 0 < α n) (hβ : ∀ n, 0 < β n)
    (hc : 0 < c)
    (he : ∀ᶠ n in atTop, c*E n ≤ α n ∧ c*E n ≤ β n ∧
      α n ≤ C*E n ∧ β n ≤ C*E n) :
    ∃ d B : ℝ, 0 < d ∧ 0 < B ∧ ∀ n,
      d*E n ≤ α n ∧ d*E n ≤ β n ∧ α n ≤ B*E n ∧ β n ≤ B*E n := by
  let F := fun n => max (max (α n/E n) (β n/E n)) (max (E n/α n) (E n/β n))
  have hf : ∀ᶠ n in atTop, F n ≤ max C (1/c) := by
    filter_upwards [he] with n hn
    have ha : α n/E n ≤ C := (div_le_iff₀ (hE n)).mpr hn.2.2.1
    have hb : β n/E n ≤ C := (div_le_iff₀ (hE n)).mpr hn.2.2.2
    have hai : E n/α n ≤ 1/c := by
      apply (div_le_iff₀ (hα n)).mpr
      have hh := (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hn.1)
      simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul,mul_one] using hh
    have hbi : E n/β n ≤ 1/c := by
      apply (div_le_iff₀ (hβ n)).mpr
      have hh := (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hn.2.1)
      simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul,mul_one] using hh
    exact max_le ((max_le ha hb).trans (le_max_left _ _))
      ((max_le hai hbi).trans (le_max_right _ _))
  have hfbound : atTop.IsBoundedUnder (· ≤ ·) F := ⟨max C (1/c),hf⟩
  obtain ⟨B0,hB0⟩ := hfbound.bddAbove_range
  let B := max B0 0+1
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨1/B,B,one_div_pos.mpr hB,hB,?_⟩
  intro n
  have hn : F n ≤ B := (hB0 (mem_range_self n)).trans
    ((le_max_left B0 0).trans (by dsimp only [B]; linarith))
  have ha : α n/E n ≤ B := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hb : β n/E n ≤ B := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hai : E n/α n ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hbi : E n/β n ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  refine ⟨?_,?_,(div_le_iff₀ (hE n)).mp ha,(div_le_iff₀ (hE n)).mp hb⟩
  · have hh := (div_le_iff₀ (hα n)).mp hai
    have hd : E n/B ≤ α n := (div_le_iff₀ hB).mpr (by simpa only [mul_comm] using hh)
    simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul,mul_one] using hd
  · have hh := (div_le_iff₀ (hβ n)).mp hbi
    have hd : E n/B ≤ β n := (div_le_iff₀ hB).mpr (by simpa only [mul_comm] using hh)
    simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul,mul_one] using hd

/-- All-index actual source mass comparison. The sole remaining analytic
input is the separately proved global Pohozaev/flux product bound. -/
theorem actual_source_mass_comparison_all_indices_of_product (D : Domain)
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
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ n,
      c*solutionEnergy (Z n) ≤ (∫ x in D.region,((Z n).v x)^(p n)) ∧
      c*solutionEnergy (Z n) ≤ (∫ x in D.region,((Z n).u x)^(q n)) ∧
      (∫ x in D.region,((Z n).v x)^(p n)) ≤ B*solutionEnergy (Z n) ∧
      (∫ x in D.region,((Z n).u x)^(q n)) ≤ B*solutionEnergy (Z n) := by
  obtain ⟨c,hc,he⟩ := actual_source_mass_comparison_of_product D hg
    p q hp hq hpt hqt Z hEt hC hproduct
  exact positive_mass_comparison_all_indices
    (fun n => (actual_normalized_energy_source D hg (hp n) (hq n) (Z n)).1)
    (fun n => positive_domain_power_integral D (by linarith [hp n])
      (Z n).continuous_v (Z n).positive_v)
    (fun n => positive_domain_power_integral D (by linarith [hq n])
      (Z n).continuous_u (Z n).positive_u) hc he

end PlanarPDE.AllPathSourceRobin
