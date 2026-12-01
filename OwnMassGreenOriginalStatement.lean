import OwnMassGreenActualCompactC1
import AllPathSourceRobinGivenPath

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.OwnMassGreen
open CommonConcentration AllPathSourceRobin NormalizedBoundary LeastEnergy.Actual
open RadialPower.SignedGreen RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- Literal own-mass C1 convergence on the original closed domain away
from the one actual concentration point. Spatial derivatives on the
boundary are within the closure; on the open domain they are ordinary. -/
structure OwnMassGreenCompactConvergence (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (Z : ∀n,Solution D (p n) (q n)) (a : closure D.region) : Prop where
  closed_regular : ∀ᶠn in atTop,
    ContDiffOn ℝ 1 (fun z=>(Z n).u z/(∫y in D.region,((Z n).v y)^(p n))) (closure D.region) ∧
    ContDiffOn ℝ 1 (fun z=>(Z n).v z/(∫y in D.region,((Z n).u y)^(q n))) (closure D.region)
  compact_C1 : ∀K : Set Plane,IsCompact K → K⊆closure D.region → (a:Plane)∉K →
    ∀ε>0,∀ᶠn in atTop,∀x∈K,
      |(Z n).u x/(∫y in D.region,((Z n).v y)^(p n))-
        canonicalGreen D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,a)|+
      ‖fderivWithin ℝ (fun z=>(Z n).u z/(∫y in D.region,((Z n).v y)^(p n)))
        (closure D.region) x-canonicalSpatialDerivative D.isOpen
          (D.compact.isBounded.subset subset_closure) hg (x,a)‖+
      |(Z n).v x/(∫y in D.region,((Z n).u y)^(q n))-
        canonicalGreen D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,a)|+
      ‖fderivWithin ℝ (fun z=>(Z n).v z/(∫y in D.region,((Z n).u y)^(q n)))
        (closure D.region) x-canonicalSpatialDerivative D.isOpen
          (D.compact.isBounded.subset subset_closure) hg (x,a)‖<ε

private theorem probability_index_congr (D : Domain)
    (w : ℕ→Plane→ℝ) (hw : ∀n,ContinuousOn (w n) (closure D.region))
    (hpos : ∀n,∀x∈D.region,0<w n x) (r : ℕ→ℝ)
    {i j : ℕ} (hi : 0<r i) (hj : 0<r j) (he : i=j) :
    domainPowerClosureProbability D (w i) (hw i) (hpos i) (r i) hi =
      domainPowerClosureProbability D (w j) (hw j) (hpos j) (r j) hj := by
  subst j
  rfl

/-- Complete original own-mass Green corollary on the same given path.
The concentration germ contains only the actual energy probabilities.
Finite early exponents are unrestricted and no sparse subpath is selected. -/
theorem original_all_path_own_mass_green (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    (hEt : Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1))) (a : closure D.region)
    (hconc : EnergyConcentrationGerm D p q Z a) (ha : (a:Plane)∈D.region) :
    OwnMassGreenCompactConvergence D hg p q Z a := by
  obtain ⟨N,hpE,hqE,hV,hU⟩ := hconc
  obtain ⟨M,hM⟩ := eventual_exponents_above_two hpt hqt
  have hp2 : ∀n,2≤p (n+(M+N)) := fun n=>(hM _ (by omega)).1
  have hq2 : ∀n,2≤q (n+(M+N)) := fun n=>(hM _ (by omega)).2
  have hsM : StrictMono (fun n : ℕ=>n+M) := fun _ _ h=>Nat.add_lt_add_right h M
  have hs : StrictMono (fun n : ℕ=>n+(M+N)) := fun _ _ h=>Nat.add_lt_add_right h (M+N)
  have hV2 : Tendsto (fun n=>domainPowerClosureProbability D (Z (n+(M+N))).v
      (Z (n+(M+N))).continuous_v (Z (n+(M+N))).positive_v
      (p (n+(M+N))+1) (by linarith [hp2 n])) atTop (𝓝 (diracProba a)) := by
    apply (hV.comp hsM.tendsto_atTop).congr'
    apply Eventually.of_forall
    intro n
    dsimp only [Function.comp_def]
    exact probability_index_congr D (fun k=>(Z k).v)
      (fun k=>(Z k).continuous_v) (fun k=>(Z k).positive_v)
      (fun k=>p k+1) _ _ (Nat.add_assoc n M N)
  have hU2 : Tendsto (fun n=>domainPowerClosureProbability D (Z (n+(M+N))).u
      (Z (n+(M+N))).continuous_u (Z (n+(M+N))).positive_u
      (q (n+(M+N))+1) (by linarith [hq2 n])) atTop (𝓝 (diracProba a)) := by
    apply (hU.comp hsM.tendsto_atTop).congr'
    apply Eventually.of_forall
    intro n
    dsimp only [Function.comp_def]
    exact probability_index_congr D (fun k=>(Z k).u)
      (fun k=>(Z k).continuous_u) (fun k=>(Z k).positive_u)
      (fun k=>q k+1) _ _ (Nat.add_assoc n M N)
  have hC1 := actual_own_mass_compact_C1_above_two D hg
    (fun n=>p (n+(M+N))) (fun n=>q (n+(M+N))) hp2 hq2
    (hpt.comp hs.tendsto_atTop) (hqt.comp hs.tendsto_atTop)
    (fun n=>Z (n+(M+N))) (hEt.comp hs.tendsto_atTop) a hV2 hU2 ha
  constructor
  · apply eventually_of_shift (M+N)
    apply Eventually.of_forall
    intro n
    have hP := actual_solution_rescaled_poisson D hg (hp2 n) (hq2 n) (Z (n+(M+N)))
      (∫y in D.region,((Z (n+(M+N))).v y)^(p (n+(M+N))))
      (∫y in D.region,((Z (n+(M+N))).u y)^(q (n+(M+N))))
    exact ⟨hP.2.2.1,hP.2.2.2.1⟩
  · intro K hK hKsub haK ε hε
    exact eventually_of_shift (M+N) (hC1 K hK hKsub haK ε hε)

/-- An everywhere positive-exponent formulation is also available, without
any artificial uniform exponent threshold or fixed exponent ordering. -/
theorem original_all_path_own_mass_green_positive (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    (hEt : Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1))) (a : closure D.region)
    (hV : Tendsto (fun n=>domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n+1) (by linarith [hp n])) atTop (𝓝 (diracProba a)))
    (hU : Tendsto (fun n=>domainPowerClosureProbability D (Z n).u
      (Z n).continuous_u (Z n).positive_u (q n+1) (by linarith [hq n])) atTop (𝓝 (diracProba a)))
    (ha : (a:Plane)∈D.region) : OwnMassGreenCompactConvergence D hg p q Z a := by
  apply original_all_path_own_mass_green D hg p q hpt hqt Z hEt a _ ha
  refine ⟨0,(fun n=>by simpa using (show 0<p n+1 by linarith [hp n])),
    (fun n=>by simpa using (show 0<q n+1 by linarith [hq n])),?_,?_⟩
  · simpa only [Nat.add_zero] using hV
  · simpa only [Nat.add_zero] using hU

/-- The displayed boundary derivative is the ordinary Frechet derivative
at every interior point, for both the solution and the actual Green field. -/
theorem closure_derivative_eq_ordinary (D : Domain) (f : Plane→ℝ) {x : Plane}
    (hx : x∈D.region) : fderivWithin ℝ f (closure D.region) x=fderiv ℝ f x :=
  fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure)

end PlanarPDE.OwnMassGreen
