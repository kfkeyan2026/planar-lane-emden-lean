import PaperEnergyGapTail
import PaperGivenConcentration
import PaperLeastEnergyRobinExtraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual
open PlanarPDE.AllPathSourceRobin
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- All source information is derived from the given energy concentration
germ at the prescribed point. The original sequence itself is retained. -/
theorem original_concentration_two_point_gap (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) (p q : ℕ→ℝ)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    (hEt : Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 atomMass))
    (a : closure D.region) (hconc : EnergyConcentrationGerm D p q Z a) :
    (a:Plane)∈D.region ∧ ∀b∈D.region,
      ((64*Real.pi^2*Real.exp 1*(Perron.robinValue D hg a-Perron.robinValue D hg b):ℝ):EReal) ≤
        liminf (fun n => (((P (p n) (q n))^2 *
          (solutionEnergy (Z n)-minimumEnergy D (p n) (q n)):ℝ):EReal)) atTop := by
  obtain ⟨ha,N,hp,hq,hV,hU⟩ :=
    original_energy_concentration_source_tail D hg p q hpt hqt Z hEt a hconc
  exact ⟨ha,shifted_source_energy_gap_liminf D hg hconn a ha p q hpt hqt Z hEt N hp hq hV hU⟩

/-- Proposition 2.11: the minimum in the sharp energy-gap inequality is
attained by the actual Robin function, and literal o(P^-2) excess energy
forces the given concentration point to be a global minimum. -/
theorem proposition_2_11 (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) (p q : ℕ→ℝ)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    (hEt : Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 atomMass))
    (a : closure D.region) (hconc : EnergyConcentrationGerm D p q Z a) :
    (a:Plane)∈D.region ∧
      (∃b∈D.region, IsLeast (Perron.robinValue D hg '' D.region) (Perron.robinValue D hg b) ∧
        ((64*Real.pi^2*Real.exp 1*(Perron.robinValue D hg a-Perron.robinValue D hg b):ℝ):EReal) ≤
          liminf (fun n => (((P (p n) (q n))^2 *
            (solutionEnergy (Z n)-minimumEnergy D (p n) (q n)):ℝ):EReal)) atTop) ∧
      (Asymptotics.IsLittleO atTop
        (fun n=>solutionEnergy (Z n)-minimumEnergy D (p n) (q n))
        (fun n=>(P (p n) (q n)^2)⁻¹) →
        IsLeast (Perron.robinValue D hg '' D.region) (Perron.robinValue D hg a)) := by
  obtain ⟨ha,hgap⟩ := original_concentration_two_point_gap D hg hconn p q hpt hqt Z hEt a hconc
  obtain ⟨b,hb,hmin⟩ := robin_minimum_attained D hg hconn
  refine ⟨ha,⟨b,hb,hmin,hgap b hb⟩,?_⟩
  intro hsmall
  exact robin_minimum_of_scaled_gap_zero D hg ha _
    (scaled_gap_zero_of_littleO p q (fun n=>solutionEnergy (Z n))
      (fun n=>minimumEnergy D (p n) (q n)) hsmall) hgap

/-- Every prescribed common concentration point of an actual least-energy
path minimizes the genuine Robin function, with no exponent-ratio assumption. -/
theorem original_least_energy_robin_minimum (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) (p q : ℕ→ℝ)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) (hleast : ∀n,IsLeastEnergy (Z n))
    (a : closure D.region) (hconc : EnergyConcentrationGerm D p q Z a) :
    (a:Plane)∈D.region ∧
      IsLeast (Perron.robinValue D hg '' D.region) (Perron.robinValue D hg a) := by
  have hEt := least_energy_scaled_tendsto D hg hconn p q hpt hqt Z hleast
  obtain ⟨ha,hgap⟩ := original_concentration_two_point_gap D hg hconn p q hpt hqt Z hEt a hconc
  refine ⟨ha,robin_minimum_of_scaled_gap_zero D hg ha _ ?_ hgap⟩
  have hz : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  apply hz.congr'
  filter_upwards [hpt.eventually_ge_atTop 2,hqt.eventually_ge_atTop 2] with n hn hm
  rw [minimumEnergy_eq_of_isLeastEnergy D hg hconn hn hm (Z n) (hleast n),sub_self,mul_zero]

end PlanarArxiv.Concentration
