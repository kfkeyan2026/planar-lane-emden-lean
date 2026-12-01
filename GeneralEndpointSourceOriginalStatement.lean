import GeneralEndpointSourceActualMass
import GeneralEndpointSourceMeasures
import GeneralEndpointSourceGreenScaling

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.GeneralEndpointSource
open EnergyGrowth CommonConcentration AllPathSourceRobin NormalizedBoundary LeastEnergy.Actual
open OwnMassGreen RadialPower.SignedGreen RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The unnormalized source measures on a cofinite part of exactly the
given path. A finite early exponent need not define a positive power
measure; no sparse subsequence is selected. -/
def EndpointSourceFiniteMeasures (D : Domain) (p q : ℕ→ℝ)
    (Z : ∀n,Solution D (p n) (q n)) (a : closure D.region) : Prop :=
  ∃N : ℕ,∃hp : ∀n,0<p (n+N),∃hq : ∀n,0<q (n+N),
    Tendsto (fun n=>Real.toNNReal (p (n+N)) •
      domainPowerClosureFinite D (Z (n+N)).v (Z (n+N)).continuous_v (p (n+N)) (hp n))
      atTop (𝓝 (Real.toNNReal (4*Real.pi) • (diracProba a).toFiniteMeasure)) ∧
    Tendsto (fun n=>Real.toNNReal (p (n+N)) •
      domainPowerClosureFinite D (Z (n+N)).u (Z (n+N)).continuous_u (q (n+N)) (hq n))
      atTop (𝓝 (Real.toNNReal (4*Real.pi*Real.exp 1) • (diracProba a).toFiniteMeasure))

/-- All original endpoint conclusions, including literal source weak
limits and the full p-scaled Green first jets at boundary points. -/
structure GeneralEndpointSourceConclusions (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (Z : ∀n,Solution D (p n) (q n)) (a : closure D.region) : Prop where
  masses : EndpointSourceMassLimits D p q Z
  finite_measures : EndpointSourceFiniteMeasures D p q Z a
  source_tests : ∀ψ : Plane→ℝ,ContinuousOn ψ (closure D.region) →
    Tendsto (fun n=>p n*(∫x in D.region,ψ x*((Z n).v x)^(p n)))
      atTop (𝓝 (4*Real.pi*ψ a)) ∧
    Tendsto (fun n=>p n*(∫x in D.region,ψ x*((Z n).u x)^(q n)))
      atTop (𝓝 (4*Real.pi*Real.exp 1*ψ a))
  small_peak : Tendsto (fun n=>peak D (Z n).u) atTop (𝓝 1)
  closed_regular : ∀ᶠn in atTop,
    ContDiffOn ℝ 1 (fun y=>p n*(Z n).u y) (closure D.region) ∧
    ContDiffOn ℝ 1 (fun y=>p n*(Z n).v y) (closure D.region)
  compact_green : ∀K : Set Plane,IsCompact K → K⊆closure D.region → (a:Plane)∉K →
    ∀ε>0,∀ᶠn in atTop,∀x∈K,
      |p n*(Z n).u x-(4*Real.pi)*canonicalGreen D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,a)|+
      ‖fderivWithin ℝ (fun y=>p n*(Z n).u y) (closure D.region) x-
        (4*Real.pi) • canonicalSpatialDerivative D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,a)‖+
      |p n*(Z n).v x-(4*Real.pi*Real.exp 1)*canonicalGreen D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,a)|+
      ‖fderivWithin ℝ (fun y=>p n*(Z n).v y) (closure D.region) x-
        (4*Real.pi*Real.exp 1) • canonicalSpatialDerivative D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,a)‖<ε

/-- Complete general-domain endpoint-source corollary on the original
given energy-concentrating path. Early exponents are unrestricted, and
neither an exponent ordering nor a bound on the larger maximum is added. -/
theorem original_general_domain_endpoint_source_coefficients (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    (hEt : Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1))) (a : closure D.region)
    (hconc : EnergyConcentrationGerm D p q Z a) (ha : (a:Plane)∈D.region)
    (hr : Tendsto (fun n=>q n/p n) atTop atTop) :
    GeneralEndpointSourceConclusions D hg p q Z a := by
  obtain ⟨⟨N,hp,hq,hsource⟩,_hfull⟩ :=
    source_robin_conclusions_of_energy_concentration_germ D hg p q hpt hqt Z hEt a hconc ha
  have hs : StrictMono (fun n : ℕ=>n+N) := fun _ _ h=>Nat.add_lt_add_right h N
  have hpt' := hpt.comp hs.tendsto_atTop
  have hqt' := hqt.comp hs.tendsto_atTop
  have hr' := hr.comp hs.tendsto_atTop
  have hmass := actual_endpoint_source_mass_limits_of_product D hg
    (fun n=>p (n+N)) (fun n=>q (n+N)) hp hq hpt' hqt' (fun n=>Z (n+N))
    (hEt.comp hs.tendsto_atTop) hsource.source_product_energy hr'
  have hpeak0 : ((Real.exp 1 : ℝ) : EReal) ≤
      liminf (fun n=>((peak D (Z n).v : ℝ) : EReal)) atTop := by
    calc
      ((Real.exp 1 : ℝ) : EReal) ≤
          liminf (fun n=>((peak D (Z (n+N)).v : ℝ) : EReal)) atTop := hmass.large_peak
      _ = liminf (fun n=>((peak D (Z n).v : ℝ) : EReal)) atTop :=
        liminf_nat_add (fun n=>((peak D (Z n).v : ℝ) : EReal)) N
  have hmass0 : EndpointSourceMassLimits D p q Z :=
    ⟨(tendsto_add_atTop_iff_nat N).mp hmass.energy,
      (tendsto_add_atTop_iff_nat N).mp hmass.first_source,
      (tendsto_add_atTop_iff_nat N).mp hmass.second_source,
      hpeak0⟩
  have hown := original_all_path_own_mass_green D hg p q hpt hqt Z hEt a hconc ha
  refine ⟨hmass0,?_,?_,?_,?_,?_⟩
  · refine ⟨N,fun n=>by linarith [hp n],fun n=>by linarith [hq n],?_,?_⟩
    · exact scaled_domain_powers_tendsto_dirac D (fun n=>(Z (n+N)).v)
        (fun n=>(Z (n+N)).continuous_v) (fun n=>(Z (n+N)).positive_v)
        (fun n=>p (n+N)) (fun n=>by linarith [hp n])
        (fun n=>p (n+N)) (fun n=>by linarith [hp n]) hmass.first_source hsource.source_v
    · exact scaled_domain_powers_tendsto_dirac D (fun n=>(Z (n+N)).u)
        (fun n=>(Z (n+N)).continuous_u) (fun n=>(Z (n+N)).positive_u)
        (fun n=>q (n+N)) (fun n=>by linarith [hq n])
        (fun n=>p (n+N)) (fun n=>by linarith [hp n]) hmass.second_source hsource.source_u
  · intro ψ hψ
    constructor
    · exact (tendsto_add_atTop_iff_nat N).mp (scaled_source_test_limit D (fun n=>(Z (n+N)).v)
        (fun n=>(Z (n+N)).continuous_v) (fun n=>(Z (n+N)).positive_v)
        (fun n=>p (n+N)) (fun n=>by linarith [hp n]) (fun n=>p (n+N)) a
        hmass.first_source hsource.source_v ψ hψ)
    · exact (tendsto_add_atTop_iff_nat N).mp (scaled_source_test_limit D (fun n=>(Z (n+N)).u)
        (fun n=>(Z (n+N)).continuous_u) (fun n=>(Z (n+N)).positive_u)
        (fun n=>q (n+N)) (fun n=>by linarith [hq n]) (fun n=>p (n+N)) a
        hmass.second_source hsource.source_u ψ hψ)
  · exact (tendsto_add_atTop_iff_nat N).mp (actual_small_peak_endpoint D hg
      (fun n=>p (n+N)) (fun n=>q (n+N)) hp hq hpt' hqt' (fun n=>Z (n+N))
      (hEt.comp hs.tendsto_atTop) hr')
  · apply eventually_of_shift N
    apply Eventually.of_forall
    intro n
    have hh := actual_solution_rescaled_poisson D hg (hp n) (hq n) (Z (n+N)) 1 1
    have hu := hh.2.2.1.const_smul (p (n+N))
    have hv := hh.2.2.2.1.const_smul (p (n+N))
    exact ⟨by simpa only [div_one,smul_eq_mul] using hu,
      by simpa only [div_one,smul_eq_mul] using hv⟩
  · exact own_mass_green_scaled_compact D hg p q Z a ha hown
      (by positivity) (by positivity) hmass0.first_source hmass0.second_source

/-- The opposite endpoint is the same theorem applied to the actual
component-exchanged solutions; no alternative family is selected. -/
theorem original_general_domain_endpoint_source_coefficients_opposite (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    (hEt : Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1))) (a : closure D.region)
    (hconc : EnergyConcentrationGerm D p q Z a) (ha : (a:Plane)∈D.region)
    (hr : Tendsto (fun n=>q n/p n) atTop (𝓝 0)) :
    GeneralEndpointSourceConclusions D hg q p (fun n=>(Z n).exchange) a := by
  have hEt' : Tendsto (fun n=>(2*q n*p n/(q n+p n))*solutionEnergy (Z n).exchange)
      atTop (𝓝 (8*Real.pi*Real.exp 1)) := by
    convert! hEt using 1
    funext n
    rw [LeastEnergy.solutionEnergy_exchange]
    congr 1
    ring
  have hconc' : EnergyConcentrationGerm D q p (fun n=>(Z n).exchange) a := by
    obtain ⟨N,hp,hq,hV,hU⟩ := hconc
    exact ⟨N,hq,hp,hU,hV⟩
  exact original_general_domain_endpoint_source_coefficients D hg q p hqt hpt
    (fun n=>(Z n).exchange) hEt' a hconc' ha
    (inverse_ratio_tendsto_atTop_of_ratio_zero hpt hqt hr)

end PlanarPDE.GeneralEndpointSource
