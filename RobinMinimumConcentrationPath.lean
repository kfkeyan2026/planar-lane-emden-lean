import AllPathSourceRobinGivenPath

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.RobinMinimum
open AllPathSourceRobin CommonConcentration NormalizedBoundary LeastEnergy.Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

private theorem power_probability_index_congr (D : Domain)
    (w : ℕ→Plane→ℝ) (hw : ∀n,ContinuousOn (w n) (closure D.region))
    (hpos : ∀n,∀x∈D.region,0<w n x) (r : ℕ→ℝ)
    {i j : ℕ} (hi : 0<r i) (hj : 0<r j) (he : i=j) :
    domainPowerClosureProbability D (w i) (hw i) (hpos i) (r i) hi =
      domainPowerClosureProbability D (w j) (hw j) (hpos j) (r j) hj := by
  subst j
  rfl

/-- An already given energy concentration germ has an interior center.
Only a finite shift is used to enter the accepted boundary-density regime. -/
theorem energy_concentration_germ_interior (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) (a : closure D.region)
    (hconc : EnergyConcentrationGerm D p q Z a) : (a:Plane)∈D.region := by
  obtain ⟨N,hpE,_hqE,hV,_hU⟩ := hconc
  obtain ⟨M,hM⟩ := eventual_exponents_above_two hpt hqt
  have hp2 : ∀n,2≤p (n+(M+N)) := fun n=>(hM _ (by omega)).1
  have hq2 : ∀n,2≤q (n+(M+N)) := fun n=>(hM _ (by omega)).2
  have hsM : StrictMono (fun n : ℕ=>n+M) := fun _ _ h=>Nat.add_lt_add_right h M
  have hV2 : Tendsto (fun n=>domainPowerClosureProbability D (Z (n+(M+N))).v
      (Z (n+(M+N))).continuous_v (Z (n+(M+N))).positive_v
      (p (n+(M+N))+1) (by linarith [hp2 n])) atTop (𝓝 (diracProba a)) := by
    apply (hV.comp hsM.tendsto_atTop).congr'
    apply Eventually.of_forall
    intro n
    dsimp only [Function.comp_def]
    exact power_probability_index_congr D (fun k=>(Z k).v)
      (fun k=>(Z k).continuous_v) (fun k=>(Z k).positive_v)
      (fun k=>p k+1) _ _ (Nat.add_assoc n M N)
  obtain ⟨K,_hK,hKΩ,hcenters⟩ := actual_power_dirac_centers_in_fixed_compact D
    (fun x hx=>c4_graph_implies_c2_graph (hg x hx))
  apply hKΩ
  exact hcenters (fun n=>p (n+(M+N))) (fun n=>q (n+(M+N))) hp2 hq2
    (fun n=>Z (n+(M+N))) (fun n=>(Z (n+(M+N))).v) (fun _=>Or.inr rfl)
    (fun n=>p (n+(M+N))+1) (fun n=>by linarith [hp2 n]) a hV2

/-- Least energy supplies the actual energy limit internally. The two
source limits concern the original prescribed solutions after one finite
shift, at the original prescribed energy center; no subsequence is selected. -/
theorem least_energy_concentration_path (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) (p q : ℕ→ℝ)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) (hleast : ∀n,LeastEnergy.IsLeastEnergy (Z n))
    (a : closure D.region) (hconc : EnergyConcentrationGerm D p q Z a) :
    (a:Plane)∈D.region ∧
      ∃N : ℕ,∃hp : ∀n,2≤p (n+N),∃hq : ∀n,2≤q (n+N),
        (∀n,LeastEnergy.IsLeastEnergy (Z (n+N))) ∧
        Tendsto (fun n=>domainPowerClosureProbability D (Z (n+N)).v
          (Z (n+N)).continuous_v (Z (n+N)).positive_v (p (n+N))
          (by linarith [hp n])) atTop (𝓝 (diracProba a)) ∧
        Tendsto (fun n=>domainPowerClosureProbability D (Z (n+N)).u
          (Z (n+N)).continuous_u (Z (n+N)).positive_u (q (n+N))
          (by linarith [hq n])) atTop (𝓝 (diracProba a)) := by
  have ha := energy_concentration_germ_interior D hg p q hpt hqt Z a hconc
  have hEt := least_energy_limit_without_prefix_restriction D hg hconn p q hpt hqt Z hleast
  obtain ⟨⟨N,hp,hq,hsource⟩,_⟩ :=
    source_robin_conclusions_of_energy_concentration_germ D hg p q hpt hqt Z hEt a hconc ha
  exact ⟨ha,N,hp,hq,(fun n=>hleast (n+N)),hsource.source_v,hsource.source_u⟩

end PlanarPDE.RobinMinimum
