import AllPathSourceRobinPositivePath
import AllPathSourceRobinPositiveEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.AllPathSourceRobin
open CommonConcentration NormalizedBoundary LeastEnergy.Actual
open RadialPower.SignedGreen RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

private theorem power_probability_index_congr (D : Domain)
    (w : ℕ→Plane→ℝ) (hw : ∀n,ContinuousOn (w n) (closure D.region))
    (hpos : ∀n,∀x∈D.region,0<w n x) (r : ℕ→ℝ)
    {i j : ℕ} (hi : 0<r i) (hj : 0<r j) (he : i=j) :
    domainPowerClosureProbability D (w i) (hw i) (hpos i) (r i) hi =
      domainPowerClosureProbability D (w j) (hw j) (hpos j) (r j) hj := by
  subst j
  rfl

/-- The original-path asymptotic conclusions that do not require
constructing probability measures at a finite small-exponent prefix. -/
structure SourceRobinUnshiftedLimits (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (Z : ∀n,Solution D (p n) (q n))
    (a : closure D.region) : Prop where
  boundary_derivatives : ∀ε>0,∀ᶠn in atTop,∀x∈frontier D.region,
    ‖fderivWithin ℝ (fun z=>(Z n).u z/(∫y in D.region,((Z n).v y)^(p n)))
      (closure D.region) x-canonicalSpatialDerivative D.isOpen
        (D.compact.isBounded.subset subset_closure) hg (x,a)‖<ε ∧
    ‖fderivWithin ℝ (fun z=>(Z n).v z/(∫y in D.region,((Z n).u y)^(q n)))
      (closure D.region) x-canonicalSpatialDerivative D.isOpen
        (D.compact.isBounded.subset subset_closure) hg (x,a)‖<ε
  robin_critical : DeGiorgi.smoothGradField (canonicalRobin D.isOpen
    (D.compact.isBounded.subset subset_closure) hg) a=0
  source_product_sigma : Tendsto (fun n=>
    ((∫x in D.region,((Z n).v x)^(p n))*(∫x in D.region,((Z n).u x)^(q n)))/
      ((1/(p n+1)+1/(q n+1))*solutionEnergy (Z n))) atTop (𝓝 (4*Real.pi))
  source_product_energy : Tendsto (fun n=>
    ((∫x in D.region,((Z n).v x)^(p n))*(∫x in D.region,((Z n).u x)^(q n)))/
      (solutionEnergy (Z n))^2) atTop (𝓝 ((Real.exp 1)⁻¹))
  peak_product : ((Real.exp 1 : ℝ) : EReal) ≤
    liminf (fun n=>((peak D (Z n).u*peak D (Z n).v : ℝ) : EReal)) atTop

/-- A genuine concentration germ of the given energy probabilities. Its
only inputs are the two actual energy limits at the same point after a
finite shift. The exponents here need only make those energy powers
positive; no asymptotic threshold or source conclusion is included. -/
def EnergyConcentrationGerm (D : Domain) (p q : ℕ→ℝ)
    (Z : ∀n,Solution D (p n) (q n)) (a : closure D.region) : Prop :=
  ∃N : ℕ,∃hp : ∀n,0<p (n+N)+1,∃hq : ∀n,0<q (n+N)+1,
    Tendsto (fun n=>domainPowerClosureProbability D (Z (n+N)).v
      (Z (n+N)).continuous_v (Z (n+N)).positive_v (p (n+N)+1) (hp n))
      atTop (𝓝 (diracProba a)) ∧
    Tendsto (fun n=>domainPowerClosureProbability D (Z (n+N)).u
      (Z (n+N)).continuous_u (Z (n+N)).positive_u (q (n+N)+1) (hq n))
      atTop (𝓝 (diracProba a))

/-- All eight conclusions on the same cofinite path, together with the
unshifted boundary, Robin, ratio, and liminf conclusions. -/
def SourceRobinCofiniteConclusions (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (Z : ∀n,Solution D (p n) (q n))
    (a : closure D.region) : Prop :=
  (∃N : ℕ,∃hp : ∀n,2≤p (n+N),∃hq : ∀n,2≤q (n+N),
    SourceRobinConclusions D hg (fun n=>p (n+N)) (fun n=>q (n+N))
      hp hq (fun n=>Z (n+N)) a) ∧ SourceRobinUnshiftedLimits D hg p q Z a

theorem unshifted_limits_of_tail (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) (a : closure D.region) (N : ℕ)
    (hpN : ∀n,2≤p (n+N)) (hqN : ∀n,2≤q (n+N))
    (h : SourceRobinConclusions D hg (fun n=>p (n+N)) (fun n=>q (n+N))
      hpN hqN (fun n=>Z (n+N)) a) : SourceRobinUnshiftedLimits D hg p q Z a := by
  have hsigma : Tendsto (fun n=>
      ((∫x in D.region,((Z n).v x)^(p n))*(∫x in D.region,((Z n).u x)^(q n)))/
        ((1/(p n+1)+1/(q n+1))*solutionEnergy (Z n))) atTop (𝓝 (4*Real.pi)) :=
    (tendsto_add_atTop_iff_nat N).mp h.source_product_sigma
  have henergy : Tendsto (fun n=>
      ((∫x in D.region,((Z n).v x)^(p n))*(∫x in D.region,((Z n).u x)^(q n)))/
        (solutionEnergy (Z n))^2) atTop (𝓝 ((Real.exp 1)⁻¹)) :=
    (tendsto_add_atTop_iff_nat N).mp h.source_product_energy
  refine ⟨?_,h.robin_critical,hsigma,henergy,
    positive_path_peak_liminf D hg p q hpt hqt Z henergy⟩
  intro ε hε
  exact eventually_of_shift N (h.boundary_derivatives ε hε)

/-- Full source/Robin conclusions for the originally given concentrating
path. Only a finite initial segment is removed; no sparse subsequence,
new solution family, or different concentration point is selected. -/
theorem source_robin_conclusions_of_energy_concentration_germ (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    (hEt : Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1))) (a : closure D.region)
    (hconc : EnergyConcentrationGerm D p q Z a) (ha : (a:Plane)∈D.region) :
    SourceRobinCofiniteConclusions D hg p q Z a := by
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
    exact power_probability_index_congr D (fun k=>(Z k).v)
      (fun k=>(Z k).continuous_v) (fun k=>(Z k).positive_v)
      (fun k=>p k+1) _ _ (Nat.add_assoc n M N)
  have hU2 : Tendsto (fun n=>domainPowerClosureProbability D (Z (n+(M+N))).u
      (Z (n+(M+N))).continuous_u (Z (n+(M+N))).positive_u
      (q (n+(M+N))+1) (by linarith [hq2 n])) atTop (𝓝 (diracProba a)) := by
    apply (hU.comp hsM.tendsto_atTop).congr'
    apply Eventually.of_forall
    intro n
    dsimp only [Function.comp_def]
    exact power_probability_index_congr D (fun k=>(Z k).u)
      (fun k=>(Z k).continuous_u) (fun k=>(Z k).positive_u)
      (fun k=>q k+1) _ _ (Nat.add_assoc n M N)
  have htail := source_robin_conclusions_above_two D hg
    (fun n=>p (n+(M+N))) (fun n=>q (n+(M+N))) hp2 hq2
    (hpt.comp hs.tendsto_atTop) (hqt.comp hs.tendsto_atTop)
    (fun n=>Z (n+(M+N))) (hEt.comp hs.tendsto_atTop) a hV2 hU2 ha
  exact ⟨⟨M+N,hp2,hq2,htail⟩,unshifted_limits_of_tail D hg p q hpt hqt Z a _ hp2 hq2 htail⟩

/-- For a positive-exponent path the finite initial source masses and
energies are genuinely positive, so every conclusion, including the
all-index mass constants, holds on the original unshifted sequence. -/
theorem source_robin_conclusions_of_positive_exponents (D : Domain)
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
    (ha : (a:Plane)∈D.region) : SourceRobinPositiveConclusions D hg p q hp hq Z a := by
  have hgerm : EnergyConcentrationGerm D p q Z a := by
    refine ⟨0,(fun n=>by simpa using (show 0<p n+1 by linarith [hp n])),
      (fun n=>by simpa using (show 0<q n+1 by linarith [hq n])),?_,?_⟩
    · simpa only [Nat.add_zero] using hV
    · simpa only [Nat.add_zero] using hU
  obtain ⟨⟨N,hp2,hq2,htail⟩,_⟩ :=
    source_robin_conclusions_of_energy_concentration_germ D hg p q hpt hqt Z hEt a hgerm ha
  exact positive_path_conclusions_of_tail D hg p q hp hq hpt hqt Z a
    (fun n=>actual_positive_exponent_energy_pos D hg (hp n) (hq n) (Z n)) N hp2 hq2 htail

end PlanarPDE.AllPathSourceRobin



