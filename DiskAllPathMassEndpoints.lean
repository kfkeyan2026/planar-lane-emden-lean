import DiskAllPathEnergyMeasures
import GeneralEndpointSourceOriginalStatement
import EndpointDiagonalSelection

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace PlanarPDE.DiskAllPath
open AllPathSourceRobin CommonConcentration GeneralEndpointSource

/-- The genuine energy concentration germ of every original disk path at
the same origin. Only a finite prefix is discarded. -/
theorem actual_disk_energy_concentration_germ (p q : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (S : ∀ n, Solution unitDisk (p n) (q n)) :
    EnergyConcentrationGerm unitDisk p q S diskOrigin := by
  obtain ⟨N,hN⟩ := eventual_exponents_above_two hp hq
  have hs : StrictMono (fun n : ℕ => n+N) := fun _ _ h => Nat.add_lt_add_right h N
  have hps (n : ℕ) := (hN (n+N) (Nat.le_add_left N n)).1
  have hqs (n : ℕ) := (hN (n+N) (Nat.le_add_left N n)).2
  have ht := actual_disk_energy_probabilities (fun n => S (n+N)) hps hqs
    (hp.comp hs.tendsto_atTop) (hq.comp hs.tendsto_atTop)
  exact ⟨N,fun n => by linarith [hps n],fun n => by linarith [hqs n],ht.2,ht.1⟩

/-- Scalar normalization of an actual p-scaled mass at an infinite ratio.
There is no all-index nonzero-exponent premise. -/
theorem harmonic_scale_of_endpoint {p q f : ℕ → ℝ} {L : ℝ}
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (hr : Tendsto (fun n => q n/p n) atTop atTop)
    (hf : Tendsto (fun n => p n*f n) atTop (𝓝 L)) :
    Tendsto (fun n => (2*p n*q n/(p n+q n))*f n) atTop (𝓝 (2*L)) := by
  have hi : Tendsto (fun n => p n/q n) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,inv_div] using tendsto_inv_atTop_zero.comp hr
  have hd : Tendsto (fun n => 1+p n/q n) atTop (𝓝 (1:ℝ)) := by
    simpa using hi.const_add 1
  have hc : Tendsto (fun n => 2/(1+p n/q n)) atTop (𝓝 (2:ℝ)) := by
    have ht := (tendsto_const_nhds (x := (2:ℝ))).div hd one_ne_zero
    change Tendsto (fun n : ℕ => 2/(1+p n/q n)) atTop (𝓝 ((2:ℝ)/1)) at ht
    simpa only [div_one] using ht
  apply (hc.mul hf).congr'
  filter_upwards [hp.eventually_gt_atTop 0,hq.eventually_gt_atTop 0] with n hpn hqn
  have hpq : p n+q n ≠ 0 := (add_pos hpn hqn).ne'
  field_simp
  ring

/-- Both actual endpoint source masses follow from the accepted general
endpoint theorem after its energy and origin-concentration inputs have
been proved for this very disk path. -/
theorem actual_disk_endpoint_source_masses (p q : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (S : ∀ n, Solution unitDisk (p n) (q n))
    (hr : Tendsto (fun n => q n/p n) atTop atTop) :
    Tendsto (fun n => (2*p n*q n/(p n+q n))*(∫x in unitDisk.region,((S n).v x)^(p n)))
      atTop (𝓝 (8*Real.pi)) ∧
    Tendsto (fun n => (2*p n*q n/(p n+q n))*(∫x in unitDisk.region,((S n).u x)^(q n)))
      atTop (𝓝 (8*Real.pi*Real.exp 1)) := by
  have ha : (diskOrigin:Plane)∈unitDisk.region := by
    change dist (0:Plane) 0 < 1
    simp
  have hgen := original_general_domain_endpoint_source_coefficients unitDisk disk_C4_graph
    p q hp hq S (actual_disk_energy_limit p q hp hq S) diskOrigin
    (actual_disk_energy_concentration_germ p q hp hq S) ha hr
  constructor
  · convert! harmonic_scale_of_endpoint hp hq hr hgen.masses.first_source using 1; ring
  · convert! harmonic_scale_of_endpoint hp hq hr hgen.masses.second_source using 1; ring

/-- The opposite endpoint uses only literal component exchange of the
same path, and therefore retains exactly the original solutions. -/
theorem actual_disk_opposite_source_masses (p q : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop)
    (S : ∀ n, Solution unitDisk (p n) (q n))
    (hr : Tendsto (fun n => q n/p n) atTop (𝓝 0)) :
    Tendsto (fun n => (2*p n*q n/(p n+q n))*(∫x in unitDisk.region,((S n).v x)^(p n)))
      atTop (𝓝 (8*Real.pi*Real.exp 1)) ∧
    Tendsto (fun n => (2*p n*q n/(p n+q n))*(∫x in unitDisk.region,((S n).u x)^(q n)))
      atTop (𝓝 (8*Real.pi)) := by
  have hi := inverse_ratio_tendsto_atTop_of_ratio_zero hp hq hr
  have hh := actual_disk_endpoint_source_masses q p hq hp (fun n => (S n).exchange) hi
  constructor
  · convert! hh.2 using 1
    funext n
    congr 1
    ring
  · convert! hh.1 using 1
    funext n
    congr 1
    ring

end PlanarPDE.DiskAllPath
