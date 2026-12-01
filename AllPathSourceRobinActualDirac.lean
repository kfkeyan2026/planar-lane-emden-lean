import AllPathSourceRobinSourceDirac
import AllPathSourceRobinActualMass

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.AllPathSourceRobin
open EnergyGrowth CommonConcentration NormalizedBoundary LeastEnergy.Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The complete Holder numerator has its actual energy budget along every
exponent path. The energy asymptotic, rather than a source estimate, supplies
this bound. -/
theorem energy_holder_numerator_eventually_le {I : Type*} {l : Filter I}
    {p q E : I → ℝ} {V : ℝ} (hV : 0 < V)
    (hp : ∀ n, 2 ≤ p n) (hq : ∀ n, 2 ≤ q n)
    (hpt : Tendsto p l atTop) (hqt : Tendsto q l atTop)
    (hE : ∀ n, 0 < E n)
    (hEt : Tendsto (fun n => (2*p n*q n/(p n+q n))*E n)
      l (𝓝 (8*Real.pi*Real.exp 1))) :
    ∀ᶠ n in l, V^(1/(p n+1))*(E n)^(p n/(p n+1)) ≤ 2*E n := by
  have ht := energy_holder_factor_tendsto_one hV hp hq hpt hqt hE hEt
  filter_upwards [ht.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with n hn
  have hid : V^(1/(p n+1))*(E n)^(p n/(p n+1)) =
      E n*(V/E n)^(1/(p n+1)) := by
    rw [Real.div_rpow hV.le (hE n).le]
    have hp1 : p n+1 ≠ 0 := by linarith [hp n]
    have ha : p n/(p n+1) = 1-1/(p n+1) := by field_simp; ring
    rw [ha,Real.rpow_sub (hE n),Real.rpow_one]
    ring
  rw [hid]
  nlinarith [mul_le_mul_of_nonneg_left hn.le (hE n).le]

/-- The genuine two energy probabilities concentrate at the same point;
the actual mass lower bounds then imply concentration of both nonlinear
source probabilities at that point. All Holder numerator estimates and
the two common-energy identities are supplied internally. -/
theorem actual_source_dirac_of_energy_dirac_and_lower (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    (p q : ℕ → ℝ) (hp : ∀ n, 2 ≤ p n) (hq : ∀ n, 2 ≤ q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    (hEt : Tendsto (fun n => (2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1))) (a : closure D.region)
    (hV : Tendsto (fun n => domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 (diracProba a)))
    (hU : Tendsto (fun n => domainPowerClosureProbability D (Z n).u
      (Z n).continuous_u (Z n).positive_u (q n+1) (by linarith [hq n]))
      atTop (𝓝 (diracProba a)))
    {c : ℝ} (hc : 0 < c)
    (hlower : ∀ᶠ n in atTop,
      c*solutionEnergy (Z n) ≤ (∫ x in D.region,((Z n).v x)^(p n)) ∧
      c*solutionEnergy (Z n) ≤ (∫ x in D.region,((Z n).u x)^(q n))) :
    Tendsto (fun n => domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n) (by linarith [hp n]))
      atTop (𝓝 (diracProba a)) ∧
    Tendsto (fun n => domainPowerClosureProbability D (Z n).u
      (Z n).continuous_u (Z n).positive_u (q n) (by linarith [hq n]))
      atTop (𝓝 (diracProba a)) := by
  let E := fun n => solutionEnergy (Z n)
  have hE (n : ℕ) : 0 < E n :=
    (actual_normalized_energy_source D hg (hp n) (hq n) (Z n)).1
  have hVE (n : ℕ) : (∫ x in D.region,((Z n).v x)^(p n+1)) = E n :=
    (classical_solution_energy_identity D hg
      (by linarith [hp n]) (by linarith [hq n]) (Z n)).2.2.2.1.symm
  have hUE (n : ℕ) : (∫ x in D.region,((Z n).u x)^(q n+1)) = E n := by
    obtain ⟨_,_,_,hEV,hVU⟩ := classical_solution_energy_identity D hg
      (by linarith [hp n]) (by linarith [hq n]) (Z n)
    exact hVU.symm.trans hEV.symm
  have hvol : 0 < max (volume.real D.region) 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hswap : Tendsto (fun n => (2*q n*p n/(q n+p n))*E n)
      atTop (𝓝 (8*Real.pi*Real.exp 1)) := by
    convert! hEt using 1
    ext n
    rw [add_comm (q n) (p n)]
    ring
  have hbudgetV := energy_holder_numerator_eventually_le hvol hp hq hpt hqt hE hEt
  have hbudgetU := energy_holder_numerator_eventually_le hvol hq hp hqt hpt hE hswap
  constructor
  · apply source_dirac_of_energy_dirac_and_mass_bounds D (fun n => (Z n).v)
      (fun n => (Z n).continuous_v) (fun n => (Z n).positive_v)
      p hp hpt a hV hc (by norm_num : (0:ℝ) < 2)
    · filter_upwards [hlower] with n hn
      rw [hVE]
      exact hn.1
    · filter_upwards [hbudgetV] with n hn
      rwa [hVE]
  · apply source_dirac_of_energy_dirac_and_mass_bounds D (fun n => (Z n).u)
      (fun n => (Z n).continuous_u) (fun n => (Z n).positive_u)
      q hq hqt a hU hc (by norm_num : (0:ℝ) < 2)
    · filter_upwards [hlower] with n hn
      rw [hUE]
      exact hn.2
    · filter_upwards [hbudgetU] with n hn
      rwa [hUE]

/-- The actual PDE source-concentration branch, conditional only on the
separate global Pohozaev/flux product estimate. It never takes source
concentration, local norm estimates, or mass comparison as inputs. -/
theorem actual_source_dirac_of_energy_dirac_and_product (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    (p q : ℕ → ℝ) (hp : ∀ n, 2 ≤ p n) (hq : ∀ n, 2 ≤ q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    (hEt : Tendsto (fun n => (2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1))) (a : closure D.region)
    (hV : Tendsto (fun n => domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 (diracProba a)))
    (hU : Tendsto (fun n => domainPowerClosureProbability D (Z n).u
      (Z n).continuous_u (Z n).positive_u (q n+1) (by linarith [hq n]))
      atTop (𝓝 (diracProba a)))
    {C : ℝ} (hC : 0 < C)
    (hproduct : ∀ᶠ n in atTop,
      (1/(p n+1)+1/(q n+1))*solutionEnergy (Z n) ≤
        C*(∫ x in D.region,((Z n).v x)^(p n))*(∫ x in D.region,((Z n).u x)^(q n))) :
    Tendsto (fun n => domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n) (by linarith [hp n]))
      atTop (𝓝 (diracProba a)) ∧
    Tendsto (fun n => domainPowerClosureProbability D (Z n).u
      (Z n).continuous_u (Z n).positive_u (q n) (by linarith [hq n]))
      atTop (𝓝 (diracProba a)) := by
  obtain ⟨c,hc,hbounds⟩ := actual_source_mass_comparison_of_product D hg
    p q hp hq hpt hqt Z hEt hC hproduct
  apply actual_source_dirac_of_energy_dirac_and_lower D hg p q hp hq hpt hqt Z hEt a hV hU hc
  filter_upwards [hbounds] with n hn
  exact ⟨hn.1,hn.2.1⟩

end PlanarPDE.AllPathSourceRobin
