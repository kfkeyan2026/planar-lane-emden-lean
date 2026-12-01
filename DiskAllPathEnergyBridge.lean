import DiskAllPositiveOriginalStatement
import LeastEnergyOriginalStatement
import SharpDiskGeometry
import CommonConcentrationOriginalStatement
import GeneralEndpointSourceScalar

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace PlanarPDE.DiskAllPath
open LeastEnergy LeastEnergy.Actual CommonConcentration
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

theorem disk_C4_graph : ∀ x ∈ frontier unitDisk.region,
    C4GraphBoundaryAt unitDisk.region x :=
  RadialPower.SharpSchauder.actual_disk_C4_graph 1 (by norm_num)

theorem disk_preconnected : IsPreconnected unitDisk.region :=
  (convex_ball (0 : Plane) 1).isPreconnected

/-- Every actual positive disk solution minimizes the genuine energy over
the whole positive class, because the actual fields are unique. -/
theorem actual_disk_isLeastEnergy {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (S : Solution unitDisk p q) : IsLeastEnergy S := by
  intro T
  have heq := DiskAllPositive.disk_all_positive_uniqueness hp hq S T
  obtain ⟨_,_,_,hES,_⟩ := EnergyGrowth.classical_solution_energy_identity
    unitDisk disk_C4_graph hp hq S
  obtain ⟨_,_,_,hET,_⟩ := EnergyGrowth.classical_solution_energy_identity
    unitDisk disk_C4_graph hp hq T
  change solutionEnergy S = _ at hES
  change solutionEnergy T = _ at hET
  apply le_of_eq
  rw [hES,hET]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem unitDisk.isOpen.measurableSet] with x hx
  rw [(heq x (subset_closure hx)).2]

/-- One absolute constant controls the actual energy of every disk solution,
with no exponent-ratio or radiality premise. -/
theorem actual_disk_energy_quantitative :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : ℝ, 2 ≤ p → 2 ≤ q →
      ∀ S : Solution unitDisk p q,
      (min p q)*solutionEnergy S ≤ C ∧
        |(2*p*q/(p+q))*solutionEnergy S-8*Real.pi*Real.exp 1| ≤
          C*Real.log (min p q)/(min p q) := by
  obtain ⟨C,hC,_hex,_hl,hb,_hli,_ht⟩ :=
    original_least_energy_all_exponents unitDisk disk_C4_graph disk_preconnected
  exact ⟨C,hC,fun p q hp hq S => hb p q hp hq S
    (actual_disk_isLeastEnergy (by linarith) (by linarith) S)⟩

/-- No all-index exponent assumption is added: only a finite prefix is
removed, and cofinality returns the limit to the originally supplied path. -/
theorem actual_disk_energy_limit (p q : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (S : ∀ n, Solution unitDisk (p n) (q n)) :
    Tendsto (fun n => (2*p n*q n/(p n+q n))*solutionEnergy (S n))
      atTop (𝓝 (8*Real.pi*Real.exp 1)) := by
  obtain ⟨N,hN⟩ := eventual_exponents_above_two hp hq
  have hs : StrictMono (fun n : ℕ => n+N) := fun i j hij => Nat.add_lt_add_right hij N
  have ht := least_energy_limit_without_prefix_restriction unitDisk disk_C4_graph
    disk_preconnected (fun n => p (n+N)) (fun n => q (n+N))
    (hp.comp hs.tendsto_atTop) (hq.comp hs.tendsto_atTop) (fun n => S (n+N))
    (fun n => actual_disk_isLeastEnergy
      (by linarith [(hN (n+N) (Nat.le_add_left N n)).1])
      (by linarith [(hN (n+N) (Nat.le_add_left N n)).2]) (S (n+N)))
  exact (tendsto_add_atTop_iff_nat N).mp ht

theorem actual_disk_endpoint_energy_limit (p q : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (S : ∀ n, Solution unitDisk (p n) (q n))
    (hr : Tendsto (fun n => q n/p n) atTop atTop) :
    Tendsto (fun n => p n*solutionEnergy (S n)) atTop (𝓝 (4*Real.pi*Real.exp 1)) := by
  obtain ⟨N,hN⟩ := eventual_exponents_above_two hp hq
  have hs : StrictMono (fun n : ℕ => n+N) := fun i j hij => Nat.add_lt_add_right hij N
  have ht := GeneralEndpointSource.endpoint_energy_scale
    (E := fun n => solutionEnergy (S (n+N)))
    (fun n => show 0 < p (n+N) by linarith [(hN (n+N) (Nat.le_add_left N n)).1])
    (fun n => show 0 < q (n+N) by linarith [(hN (n+N) (Nat.le_add_left N n)).2])
    (hr.comp hs.tendsto_atTop)
    ((actual_disk_energy_limit p q hp hq S).comp hs.tendsto_atTop)
  have ht' : Tendsto (fun n => p (n+N)*solutionEnergy (S (n+N)))
      atTop (𝓝 (4*Real.pi*Real.exp 1)) := by convert ht using 1; ring
  exact (tendsto_add_atTop_iff_nat N).mp ht'

theorem actual_disk_opposite_endpoint_energy_limit (p q : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (S : ∀ n, Solution unitDisk (p n) (q n))
    (hr : Tendsto (fun n => p n/q n) atTop atTop) :
    Tendsto (fun n => q n*solutionEnergy (S n)) atTop (𝓝 (4*Real.pi*Real.exp 1)) := by
  obtain ⟨N,hN⟩ := eventual_exponents_above_two hp hq
  have hs : StrictMono (fun n : ℕ => n+N) := fun i j hij => Nat.add_lt_add_right hij N
  have hEt : Tendsto (fun n => (2*q (n+N)*p (n+N)/(q (n+N)+p (n+N)))*
      solutionEnergy (S (n+N))) atTop (𝓝 (8*Real.pi*Real.exp 1)) := by
    convert (actual_disk_energy_limit p q hp hq S).comp hs.tendsto_atTop using 1
    funext n
    dsimp only [Function.comp_def]
    ring
  have ht := GeneralEndpointSource.endpoint_energy_scale
    (E := fun n => solutionEnergy (S (n+N)))
    (fun n => show 0 < q (n+N) by linarith [(hN (n+N) (Nat.le_add_left N n)).2])
    (fun n => show 0 < p (n+N) by linarith [(hN (n+N) (Nat.le_add_left N n)).1])
    (hr.comp hs.tendsto_atTop) hEt
  have ht' : Tendsto (fun n => q (n+N)*solutionEnergy (S (n+N)))
      atTop (𝓝 (4*Real.pi*Real.exp 1)) := by convert ht using 1; ring
  exact (tendsto_add_atTop_iff_nat N).mp ht'

end PlanarPDE.DiskAllPath
