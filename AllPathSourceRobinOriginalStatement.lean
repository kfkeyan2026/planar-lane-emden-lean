import AllPathSourceRobinConclusionData
import AllPathSourceRobinActualProductLimits

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.AllPathSourceRobin
open CommonConcentration NormalizedBoundary LeastEnergy.Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- Every already selected concentration path satisfies all source and
Robin conclusions, with no boundary-flux, Pohozaev, or product premise. -/
theorem source_robin_conclusions_above_two (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (hp : ∀n,2≤p n) (hq : ∀n,2≤q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    (hEt : Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1))) (a : closure D.region)
    (hV : Tendsto (fun n=>domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n+1) (by linarith [hp n])) atTop (𝓝 (diracProba a)))
    (hU : Tendsto (fun n=>domainPowerClosureProbability D (Z n).u
      (Z n).continuous_u (Z n).positive_u (q n+1) (by linarith [hq n])) atTop (𝓝 (diracProba a)))
    (ha : (a:Plane)∈D.region) : SourceRobinConclusions D hg p q hp hq Z a := by
  obtain ⟨hVsource,hUsource⟩ := actual_source_dirac_of_energy_dirac D hg p q hp hq hpt hqt Z hEt a hV hU
  obtain ⟨hσ,hE,hpeak⟩ := actual_source_product_limits D hg p q hp hq hpt hqt Z hEt a hV hU ha
  exact ⟨actual_source_mass_comparison_all_indices D hg p q hp hq hpt hqt Z hEt,
    hVsource,hUsource,actual_boundary_green_flux D hg p q hp hq hpt hqt Z hEt a hV hU,
    actual_common_concentration_robin_critical D hg p q hp hq hpt hqt Z hEt a hV hU ha,
    hσ,hE,hpeak⟩

/-- Full original source-concentration/Robin proposition. The original
exponent sequences have no all-index lower-bound assumption. The actual
finite prefix is removed inside the accepted common-concentration
selection, and every conclusion concerns precisely that same subsequence.
The second clause supplies the actual energy limit for least-energy paths. -/
theorem original_all_path_source_robin (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) :
    ∃K : Set Plane,IsCompact K ∧ K⊆D.region ∧
      (∀p q : ℕ→ℝ,Tendsto p atTop atTop → Tendsto q atTop atTop →
        ∀Z : ∀n,Solution D (p n) (q n),
        Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
          atTop (𝓝 (8*Real.pi*Real.exp 1)) →
        ∀j : ℕ→ℕ,StrictMono j → HasSourceRobinSubsequence D hg Z K j) ∧
      (∀p q : ℕ→ℝ,Tendsto p atTop atTop → Tendsto q atTop atTop →
        ∀Z : ∀n,Solution D (p n) (q n),(∀n,LeastEnergy.IsLeastEnergy (Z n)) →
        ∀j : ℕ→ℕ,StrictMono j → HasSourceRobinSubsequence D hg Z K j) := by
  obtain ⟨K,hK,hsub,hcommon,_hleast⟩ := original_common_concentration_all_paths D hg hconn
  have hall : ∀p q : ℕ→ℝ,Tendsto p atTop atTop → Tendsto q atTop atTop →
      ∀Z : ∀n,Solution D (p n) (q n),
      Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
        atTop (𝓝 (8*Real.pi*Real.exp 1)) →
      ∀j : ℕ→ℕ,StrictMono j → HasSourceRobinSubsequence D hg Z K j := by
    intro p q hpt hqt Z hEt j hj
    obtain ⟨k,hk,hjk,hp,hq,a,ha,hconc⟩ := hcommon p q hpt hqt Z hEt j hj
    refine ⟨k,hk,hjk,hp,hq,a,ha,hconc,?_⟩
    apply source_robin_conclusions_above_two D hg
      (fun n=>p (j (k n))) (fun n=>q (j (k n))) hp hq
      (hpt.comp hjk.tendsto_atTop) (hqt.comp hjk.tendsto_atTop)
      (fun n=>Z (j (k n))) (hEt.comp hjk.tendsto_atTop) a hconc.1 hconc.2.1
    exact hsub ha
  refine ⟨K,hK,hsub,hall,?_⟩
  intro p q hpt hqt Z hZ j hj
  exact hall p q hpt hqt Z
    (least_energy_limit_without_prefix_restriction D hg hconn p q hpt hqt Z hZ) j hj

end PlanarPDE.AllPathSourceRobin
