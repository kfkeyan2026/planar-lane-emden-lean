import RobinMinimumActualGreenComparison
import RobinMinimumTransportLimit
import RobinMinimumConcentrationPath
import RobinMinimumFiniteConcentration

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.RobinMinimum
open NormalizedBoundary AllPathSourceRobin
open RadialPower.MatchingGreen RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- Global Robin minimum for every given common energy concentration
point of the given least-energy path. No exponent ratio or source
concentration assumption is imposed, and no further sparse path is chosen. -/
theorem original_least_energy_robin_minimum (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) (p q : ℕ→ℝ)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) (hleast : ∀n,LeastEnergy.IsLeastEnergy (Z n))
    (a : closure D.region) (hconc : EnergyConcentrationGerm D p q Z a) :
    (a:Plane)∈D.region ∧
      IsLeast ((canonicalRobin D.isOpen (D.compact.isBounded.subset subset_closure) hg) '' D.region)
        (canonicalRobin D.isOpen (D.compact.isBounded.subset subset_closure) hg a) := by
  obtain ⟨ha,N,hp,hq,hL,hV,hU⟩ := least_energy_concentration_path D hg hconn p q hpt hqt Z hleast a hconc
  refine ⟨ha,⟨(a:Plane),ha,rfl⟩,?_⟩
  rintro r ⟨b,hb,rfl⟩
  obtain ⟨T⟩ := exists_actual_area_transport D.isOpen hconn ha hb
  have ht := actual_transport_source_difference_limit D hg a ha hb T
    (fun n=>p (n+N)) (fun n=>q (n+N))
    (fun n=>by linarith [hp n]) (fun n=>by linarith [hq n]) (fun n=>Z (n+N)) hV hU
  have hle : canonicalRobin D.isOpen (D.compact.isBounded.subset subset_closure) hg a-
      canonicalRobin D.isOpen (D.compact.isBounded.subset subset_closure) hg b≤0 := by
    apply le_of_tendsto ht
    apply Eventually.of_forall
    intro n
    apply div_nonpos_of_nonpos_of_nonneg
    · exact actual_least_energy_green_difference_nonpos D hg hconn (hp n) (hq n) (Z (n+N)) (hL n) T
    · exact mul_nonneg
        (domain_positive_power_integral_pos D (Z (n+N)).continuous_v
          (Z (n+N)).positive_v (by linarith [hp n])).le
        (domain_positive_power_integral_pos D (Z (n+N)).continuous_u
          (Z (n+N)).positive_u (by linarith [hq n])).le
  exact sub_nonpos.mp hle

/-- Every concentration point along every prescribed subsequence has the
same global minimum property. The concentration point is never reselected. -/
theorem original_least_energy_robin_minimum_subsequence (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) (p q : ℕ→ℝ)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) (hleast : ∀n,LeastEnergy.IsLeastEnergy (Z n))
    (j : ℕ→ℕ) (hj : StrictMono j) (a : closure D.region)
    (hconc : EnergyConcentrationGerm D (p∘j) (q∘j) (fun n=>Z (j n)) a) :
    (a:Plane)∈D.region ∧
      IsLeast ((canonicalRobin D.isOpen (D.compact.isBounded.subset subset_closure) hg) '' D.region)
        (canonicalRobin D.isOpen (D.compact.isBounded.subset subset_closure) hg a) :=
  original_least_energy_robin_minimum D hg hconn (p∘j) (q∘j)
    (hpt.comp hj.tendsto_atTop) (hqt.comp hj.tendsto_atTop) (fun n=>Z (j n))
    (fun n=>hleast (j n)) a hconc

/-- Direct original finite-measure interface. Both literal scaled energy
measures converge to the original mass 8*pi*e at the prescribed a.
Only a finite positive-exponent tail is used; its probability normalization
is derived, not supplied as an additional hypothesis. -/
theorem original_least_energy_robin_minimum_of_scaled_finite_limits (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) (p q : ℕ→ℝ)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) (hleast : ∀n,LeastEnergy.IsLeastEnergy (Z n))
    (a : closure D.region) (N : ℕ) (hp : ∀n,0<p (n+N)) (hq : ∀n,0<q (n+N))
    (hV : Tendsto (fun n=>Real.toNNReal (2*p (n+N)*q (n+N)/(p (n+N)+q (n+N))) •
      CommonConcentration.domainPowerClosureFinite D (Z (n+N)).v (Z (n+N)).continuous_v
        (p (n+N)+1) (by linarith [hp n]))
      atTop (𝓝 (Real.toNNReal (8*Real.pi*Real.exp 1) • (diracProba a).toFiniteMeasure)))
    (hU : Tendsto (fun n=>Real.toNNReal (2*p (n+N)*q (n+N)/(p (n+N)+q (n+N))) •
      CommonConcentration.domainPowerClosureFinite D (Z (n+N)).u (Z (n+N)).continuous_u
        (q (n+N)+1) (by linarith [hq n]))
      atTop (𝓝 (Real.toNNReal (8*Real.pi*Real.exp 1) • (diracProba a).toFiniteMeasure))) :
    (a:Plane)∈D.region ∧
      IsLeast ((canonicalRobin D.isOpen (D.compact.isBounded.subset subset_closure) hg) '' D.region)
        (canonicalRobin D.isOpen (D.compact.isBounded.subset subset_closure) hg a) := by
  have hs : StrictMono (fun n:ℕ=>n+N) := fun _ _ h=>Nat.add_lt_add_right h N
  apply original_least_energy_robin_minimum D hg hconn
    (fun n=>p (n+N)) (fun n=>q (n+N)) (hpt.comp hs.tendsto_atTop) (hqt.comp hs.tendsto_atTop)
    (fun n=>Z (n+N)) (fun n=>hleast (n+N)) a
  exact energy_germ_of_scaled_finite_limits D (fun n=>p (n+N)) (fun n=>q (n+N))
    hp hq (fun n=>Z (n+N)) a hV hU

end PlanarPDE.RobinMinimum
