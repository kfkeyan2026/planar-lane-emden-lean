import DiskAllPathEnergyBridge
import DiskTailLimit
import GeneralEndpointSourceMeasures

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace PlanarPDE.DiskAllPath
open LeastEnergy.Actual CommonConcentration NormalizedBoundary

def diskOrigin : closure unitDisk.region :=
  ⟨0,subset_closure (by change dist (0 : Plane) 0 < 1; simp)⟩

/-- Actual normalized energy probabilities concentrate at the origin; the
radiality and all source-tail bounds are internally supplied. -/
theorem actual_disk_energy_probabilities {p q : ℕ → ℝ}
    (S : ∀ n, Solution unitDisk (p n) (q n))
    (hp : ∀ n, 2 ≤ p n) (hq : ∀ n, 2 ≤ q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop) :
    Tendsto (fun n => domainPowerClosureProbability unitDisk (S n).u (S n).continuous_u
      (S n).positive_u (q n+1) (by linarith [hq n])) atTop (𝓝 (diracProba diskOrigin)) ∧
    Tendsto (fun n => domainPowerClosureProbability unitDisk (S n).v (S n).continuous_v
      (S n).positive_v (p n+1) (by linarith [hp n])) atTop (𝓝 (diracProba diskOrigin)) := by
  have hrad (n : ℕ) := DiskAllPositive.actual_disk_radial (S n)
    (by linarith [hp n]) (by linarith [hq n])
  constructor
  · apply probability_tendsto_dirac_of_real_compl_ball
    intro r hr
    simp_rw [domain_power_closure_probability_real_compl_ball]
    exact disk_normalized_power_tail_tendsto_u S (fun n => by linarith [hp n])
      (fun n => by linarith [hq n]) (hqt.atTop_add tendsto_const_nhds)
      (fun n => (hrad n).1) (fun n => (hrad n).2) hr
  · apply probability_tendsto_dirac_of_real_compl_ball
    intro r hr
    simp_rw [domain_power_closure_probability_real_compl_ball]
    exact disk_normalized_power_tail_tendsto_v S (fun n => by linarith [hq n])
      (fun n => by linarith [hp n]) (hpt.atTop_add tendsto_const_nhds)
      (fun n => (hrad n).1) (fun n => (hrad n).2) hr

theorem actual_disk_scaled_energy_tests_above_two {p q : ℕ → ℝ}
    (S : ∀ n, Solution unitDisk (p n) (q n))
    (hp : ∀ n, 2 ≤ p n) (hq : ∀ n, 2 ≤ q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop) :
    ∀ ψ : Plane → ℝ, ContinuousOn ψ (closure unitDisk.region) →
      Tendsto (fun n => (2*p n*q n/(p n+q n))*
        (∫ x in unitDisk.region, ψ x*((S n).u x)^(q n+1)))
          atTop (𝓝 ((8*Real.pi*Real.exp 1)*ψ 0)) ∧
      Tendsto (fun n => (2*p n*q n/(p n+q n))*
        (∫ x in unitDisk.region, ψ x*((S n).v x)^(p n+1)))
          atTop (𝓝 ((8*Real.pi*Real.exp 1)*ψ 0)) := by
  have hEt := actual_disk_energy_limit p q hpt hqt S
  have hmassU : Tendsto (fun n => (2*p n*q n/(p n+q n))*
      (∫ x in unitDisk.region,((S n).u x)^(q n+1)))
      atTop (𝓝 (8*Real.pi*Real.exp 1)) := by
    apply hEt.congr
    intro n
    obtain ⟨_,_,_,hEv,hvu⟩ := EnergyGrowth.classical_solution_energy_identity
      unitDisk disk_C4_graph (by linarith [hp n]) (by linarith [hq n]) (S n)
    change solutionEnergy (S n) = _ at hEv
    rw [hEv,hvu]
  have hmassV : Tendsto (fun n => (2*p n*q n/(p n+q n))*
      (∫ x in unitDisk.region,((S n).v x)^(p n+1)))
      atTop (𝓝 (8*Real.pi*Real.exp 1)) := by
    apply hEt.congr
    intro n
    obtain ⟨_,_,_,hEv,_⟩ := EnergyGrowth.classical_solution_energy_identity
      unitDisk disk_C4_graph (by linarith [hp n]) (by linarith [hq n]) (S n)
    change solutionEnergy (S n) = _ at hEv
    rw [hEv]
  have hprob := actual_disk_energy_probabilities S hp hq hpt hqt
  have hU := GeneralEndpointSource.scaled_source_test_limit unitDisk
    (fun n => (S n).u) (fun n => (S n).continuous_u) (fun n => (S n).positive_u)
    (fun n => q n+1) (fun n => by linarith [hq n])
    (fun n => 2*p n*q n/(p n+q n)) diskOrigin hmassU hprob.1
  have hV := GeneralEndpointSource.scaled_source_test_limit unitDisk
    (fun n => (S n).v) (fun n => (S n).continuous_v) (fun n => (S n).positive_v)
    (fun n => p n+1) (fun n => by linarith [hp n])
    (fun n => 2*p n*q n/(p n+q n)) diskOrigin hmassV hprob.2
  exact fun ψ hψ => ⟨hU ψ hψ,hV ψ hψ⟩

/-- Literal weak-test limits for the same entire real-exponent path. A finite
shift supplies the positive measure definitions, and the original integrals
are recovered by cofinality; no sparse subsequence is selected. -/
theorem actual_disk_scaled_energy_tests (p q : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (S : ∀ n, Solution unitDisk (p n) (q n)) :
    ∀ ψ : Plane → ℝ, ContinuousOn ψ (closure unitDisk.region) →
      Tendsto (fun n => (2*p n*q n/(p n+q n))*
        (∫ x in unitDisk.region, ψ x*((S n).u x)^(q n+1)))
          atTop (𝓝 ((8*Real.pi*Real.exp 1)*ψ 0)) ∧
      Tendsto (fun n => (2*p n*q n/(p n+q n))*
        (∫ x in unitDisk.region, ψ x*((S n).v x)^(p n+1)))
          atTop (𝓝 ((8*Real.pi*Real.exp 1)*ψ 0)) := by
  obtain ⟨N,hN⟩ := eventual_exponents_above_two hp hq
  have hs : StrictMono (fun n : ℕ => n+N) := fun i j hij => Nat.add_lt_add_right hij N
  have ht := actual_disk_scaled_energy_tests_above_two (fun n => S (n+N))
    (fun n => (hN (n+N) (Nat.le_add_left N n)).1)
    (fun n => (hN (n+N) (Nat.le_add_left N n)).2)
    (hp.comp hs.tendsto_atTop) (hq.comp hs.tendsto_atTop)
  intro ψ hψ
  exact ⟨(tendsto_add_atTop_iff_nat N).mp (ht ψ hψ).1,
    (tendsto_add_atTop_iff_nat N).mp (ht ψ hψ).2⟩

end PlanarPDE.DiskAllPath
