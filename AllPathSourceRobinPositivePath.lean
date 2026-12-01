import AllPathSourceRobinPositiveConclusionData
import AllPathSourceRobinOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.AllPathSourceRobin
open CommonConcentration NormalizedBoundary LeastEnergy.Actual EnergyGrowth
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- Removing a finite initial segment and restoring it does not discard
any later element of a given sequence. -/
theorem eventually_of_shift {P : ℕ→Prop} (N : ℕ)
    (h : ∀ᶠ n in atTop,P (n+N)) : ∀ᶠ n in atTop,P n := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  apply eventually_atTop.mpr
  refine ⟨K+N,?_⟩
  intro n hn
  have hN : N≤n := by omega
  have hKn : K≤n-N := by omega
  simpa only [Nat.sub_add_cancel hN] using hK (n-N) hKn

/-- The whole original sequence inherits the peak liminf from its actual
eventual PDE inequalities and its already restored source-product limit. -/
theorem positive_path_peak_liminf (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    (hproduct : Tendsto (fun n=>
      ((∫x in D.region,((Z n).v x)^(p n))*(∫x in D.region,((Z n).u x)^(q n)))/
        (solutionEnergy (Z n))^2) atTop (𝓝 ((Real.exp 1)⁻¹))) :
    ((Real.exp 1:ℝ):EReal)≤
      liminf (fun n=>((peak D (Z n).u*peak D (Z n).v:ℝ):EReal)) atTop := by
  have ht : Tendsto (fun n=>(solutionEnergy (Z n))^2/
      ((∫x in D.region,((Z n).v x)^(p n))*(∫x in D.region,((Z n).u x)^(q n))))
      atTop (𝓝 (Real.exp 1)) := by
    simpa only [inv_div,inv_inv] using hproduct.inv₀ (inv_ne_zero (Real.exp_ne_zero _))
  have hbase := EReal.tendsto_coe.mpr ht
  rw [← hbase.liminf_eq]
  have he : ∀ᶠ n in atTop,
      (((solutionEnergy (Z n))^2/
        ((∫x in D.region,((Z n).v x)^(p n))*(∫x in D.region,((Z n).u x)^(q n))):ℝ):EReal) ≤
      ((peak D (Z n).u*peak D (Z n).v:ℝ):EReal) := by
    filter_upwards [hpt.eventually (eventually_ge_atTop 2),
      hqt.eventually (eventually_ge_atTop 2)] with n hp hq
    exact_mod_cast actual_peak_product_lower D hg hp hq (Z n)
  exact liminf_le_liminf he

/-- Transfer every field from an actual tail to precisely the original
given sequence. Positivity of its finite initial energies is stated here
only as an intermediate hypothesis and is supplied by the actual PDE in
the final endpoint. -/
theorem positive_path_conclusions_of_tail (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) (a : closure D.region)
    (hE : ∀n,0<solutionEnergy (Z n)) (N : ℕ)
    (hpN : ∀n,2≤p (n+N)) (hqN : ∀n,2≤q (n+N))
    (h : SourceRobinConclusions D hg (fun n=>p (n+N)) (fun n=>q (n+N))
      hpN hqN (fun n=>Z (n+N)) a) :
    SourceRobinPositiveConclusions D hg p q hp hq Z a := by
  obtain ⟨c,C,hc,_hC,hm⟩ := h.mass_comparison
  have he : ∀ᶠ n in atTop,
      c*solutionEnergy (Z n)≤(∫x in D.region,((Z n).v x)^(p n)) ∧
      c*solutionEnergy (Z n)≤(∫x in D.region,((Z n).u x)^(q n)) ∧
      (∫x in D.region,((Z n).v x)^(p n))≤C*solutionEnergy (Z n) ∧
      (∫x in D.region,((Z n).u x)^(q n))≤C*solutionEnergy (Z n) :=
    eventually_of_shift N (Eventually.of_forall hm)
  have hmass := positive_mass_comparison_all_indices hE
    (fun n=>positive_domain_power_integral D (hp n) (Z n).continuous_v (Z n).positive_v)
    (fun n=>positive_domain_power_integral D (hq n) (Z n).continuous_u (Z n).positive_u) hc he
  have hsourceV : Tendsto (fun n=>domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n) (hp n)) atTop (𝓝 (diracProba a)) :=
    (tendsto_add_atTop_iff_nat N).mp h.source_v
  have hsourceU : Tendsto (fun n=>domainPowerClosureProbability D (Z n).u
      (Z n).continuous_u (Z n).positive_u (q n) (hq n)) atTop (𝓝 (diracProba a)) :=
    (tendsto_add_atTop_iff_nat N).mp h.source_u
  have hsigma : Tendsto (fun n=>
      ((∫x in D.region,((Z n).v x)^(p n))*(∫x in D.region,((Z n).u x)^(q n)))/
        ((1/(p n+1)+1/(q n+1))*solutionEnergy (Z n))) atTop (𝓝 (4*Real.pi)) :=
    (tendsto_add_atTop_iff_nat N).mp h.source_product_sigma
  have henergy : Tendsto (fun n=>
      ((∫x in D.region,((Z n).v x)^(p n))*(∫x in D.region,((Z n).u x)^(q n)))/
        (solutionEnergy (Z n))^2) atTop (𝓝 ((Real.exp 1)⁻¹)) :=
    (tendsto_add_atTop_iff_nat N).mp h.source_product_energy
  refine ⟨hmass,hsourceV,hsourceU,?_,h.robin_critical,hsigma,henergy,?_⟩
  · intro ε hε
    exact eventually_of_shift N (h.boundary_derivatives ε hε)
  · exact positive_path_peak_liminf D hg p q hpt hqt Z henergy

end PlanarPDE.AllPathSourceRobin
