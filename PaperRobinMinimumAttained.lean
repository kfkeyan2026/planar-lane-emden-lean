import PaperEnergyGapTail

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- The minimum energy is the physical energy of every actual least-energy
solution, using the same range of positive classical solutions. -/
theorem minimumEnergy_eq_of_isLeastEnergy (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) {p q : ℝ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (Z : Solution D p q) (hleast : IsLeastEnergy Z) :
    minimumEnergy D p q=solutionEnergy Z := by
  apply le_antisymm (minimumEnergy_le_solution D hg hconn hp hq Z)
  change solutionEnergy Z ≤ sInf (range (fun W : Solution D p q => solutionEnergy W))
  apply le_csInf ⟨solutionEnergy Z,mem_range_self Z⟩
  rintro _ ⟨W,rfl⟩
  exact hleast W

/-- The harmonic-scale energy limit holds on the full prescribed least-energy
path, with no restriction on its finite prefix. -/
theorem least_energy_scaled_tendsto (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) (p q : ℕ → ℝ)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n)) (hleast : ∀ n, IsLeastEnergy (Z n)) :
    Tendsto (fun n => P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 atomMass) := by
  apply (minimumEnergy_scaled_tendsto D hg hconn p q hpt hqt).congr'
  filter_upwards [hpt.eventually_ge_atTop 2,hqt.eventually_ge_atTop 2] with n hn hm
  rw [minimumEnergy_eq_of_isLeastEnergy D hg hconn hn hm (Z n) (hleast n)]

/-- For an actual least-energy path, concentration of both actual normalized
sources forces the prescribed point to minimize the genuine Robin function. -/
theorem least_energy_source_robin_minimum (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region)
    (a : closure D.region) (ha : (a : Plane) ∈ D.region)
    (p q : ℕ → ℝ) (hp : ∀ n, 2 ≤ p n) (hq : ∀ n, 2 ≤ q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n)) (hleast : ∀ n, IsLeastEnergy (Z n))
    (hV : Tendsto (fun n => domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n) (by linarith [hp n]))
      atTop (𝓝 (diracProba a)))
    (hU : Tendsto (fun n => domainPowerClosureProbability D (Z n).u
      (Z n).continuous_u (Z n).positive_u (q n) (by linarith [hq n]))
      atTop (𝓝 (diracProba a))) :
    IsLeast (Perron.robinValue D hg '' D.region) (Perron.robinValue D hg a) := by
  have hEt := least_energy_scaled_tendsto D hg hconn p q hpt hqt Z hleast
  have hgap : Tendsto (fun n => (P (p n) (q n))^2 *
      (solutionEnergy (Z n)-minimumEnergy D (p n) (q n))) atTop (𝓝 0) := by
    have he : (fun n => (P (p n) (q n))^2 *
        (solutionEnergy (Z n)-minimumEnergy D (p n) (q n))) = (fun _ : ℕ => (0 : ℝ)) := by
      funext n
      rw [minimumEnergy_eq_of_isLeastEnergy D hg hconn (hp n) (hq n) (Z n) (hleast n),
        sub_self,mul_zero]
    rw [he]
    exact tendsto_const_nhds
  exact robin_minimum_of_scaled_gap_zero D hg ha _ hgap
    (actual_two_point_energy_gap_liminf D hg hconn a ha p q hp hq hpt hqt Z hEt hV hU)

theorem least_energy_single_peak_robin_minimum (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region)
    (a : closure D.region) (ha : (a : Plane) ∈ D.region)
    (p q : ℕ → ℝ) (hp : ∀ n, 2 ≤ p n) (hq : ∀ n, 2 ≤ q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n)) (hleast : ∀ n, IsLeastEnergy (Z n))
    (hC : SinglePeakConclusion D hg p q (fun n => by linarith [hp n])
      (fun n => by linarith [hq n]) Z atomMass a) :
    IsLeast (Perron.robinValue D hg '' D.region) (Perron.robinValue D hg a) :=
  least_energy_source_robin_minimum D hg hconn a ha p q hp hq hpt hqt Z hleast
    hC.normalized.2.1 hC.normalized.2.2.1

/-- Robin-minimum attainment is a consequence of actual least-energy
solutions and their verified concentration. It is not a separate geometric
or boundary blow-up assumption. -/
theorem robin_minimum_attained (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) :
    ∃ a ∈ D.region,
      IsLeast (Perron.robinValue D hg '' D.region) (Perron.robinValue D hg a) := by
  classical
  let t : ℕ → ℝ := fun n => (n : ℝ)+2
  have ht2 (n : ℕ) : 2 ≤ t n := by dsimp [t]; exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have htt : Tendsto t atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  choose Z hleast _hE using fun n => GreenOperator.least_energy_attained D hg (ht2 n) (ht2 n) hconn
  have hEt := least_energy_scaled_tendsto D hg hconn t t htt htt Z hleast
  have hL : atomMass < 16*Real.pi*Real.exp 1 := by
    unfold atomMass
    nlinarith [Real.pi_pos,Real.exp_pos 1]
  obtain ⟨K,_hKc,hKD,hbase⟩ := single_peak_original_extraction D hg
  obtain ⟨k,hk,hp,hq,a,ha,hC⟩ := hbase t t htt htt Z atomMass hEt hL id strictMono_id
  refine ⟨a,hKD ha,?_⟩
  exact least_energy_single_peak_robin_minimum D hg hconn a (hKD ha)
    (fun n => t (k n)) (fun n => t (k n)) hp hq
    (htt.comp hk.tendsto_atTop) (htt.comp hk.tendsto_atTop)
    (fun n => Z (k n)) (fun n => hleast (k n)) hC

theorem robin_minimum_attains_sInf (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) :
    ∃ a ∈ D.region,
      Perron.robinValue D hg a=sInf (Perron.robinValue D hg '' D.region) := by
  obtain ⟨a,ha,hmin⟩ := robin_minimum_attained D hg hconn
  exact ⟨a,ha,hmin.csInf_eq.symm⟩

end PlanarArxiv.Concentration
