import OwnMassGreenActualRemainder
import OwnMassGreenCompactDirac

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

/-- Complete actual compact C1 convergence on an above-two path. Both
source limits, the off-pole L-infinity residuals and the same Dirichlet
equations are derived from the original PDE and energy concentration. -/
theorem actual_own_mass_compact_C1_above_two (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (hp : ∀n,2≤p n) (hq : ∀n,2≤q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    (hEt : Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1))) (a : closure D.region)
    (hV : Tendsto (fun n=>domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 (diracProba a)))
    (hU : Tendsto (fun n=>domainPowerClosureProbability D (Z n).u
      (Z n).continuous_u (Z n).positive_u (q n+1) (by linarith [hq n]))
      atTop (𝓝 (diracProba a))) (ha : (a:Plane)∈D.region) :
    ∀K : Set Plane,IsCompact K → K⊆closure D.region → (a:Plane)∉K →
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
          (D.compact.isBounded.subset subset_closure) hg (x,a)‖<ε := by
  have hg2 : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x := by
    intro x hx
    obtain ⟨e,b,ψ,I,W,c,hW,hI,hψ,hc,hG,hx,hΩ⟩ := hg x hx
    exact ⟨e,b,ψ,I,W,c,hW,hI,hψ.of_le (by norm_num),hc,hG,hx,hΩ⟩
  obtain ⟨_δ,_γ,_hδ,_hγ,_χ,_hχ,_hcompact,_hsupport,_hvalues,_hone,hsource⟩ :=
    actual_normalized_source_cutoff_data D hg2
  have hdataV (n : ℕ) := hsource (p n) (q n) (hp n) (hq n) (Z n) (Z n).v (Or.inr rfl) (p n) (by linarith [hp n])
  have hdataU (n : ℕ) := hsource (p n) (q n) (hp n) (hq n) (Z n) (Z n).u (Or.inl rfl) (q n) (by linarith [hq n])
  have hP (n : ℕ) := actual_solution_rescaled_poisson D hg (hp n) (hq n) (Z n)
    (∫y in D.region,((Z n).v y)^(p n)) (∫y in D.region,((Z n).u y)^(q n))
  obtain ⟨hsourceV,hsourceU⟩ := actual_source_dirac_of_energy_dirac D hg
    p q hp hq hpt hqt Z hEt a hV hU
  have htestV := domain_power_probability_dirac_tests D (fun n=>(Z n).v)
    (fun n=>(Z n).continuous_v) (fun n=>(Z n).positive_v) p (fun n=>by linarith [hp n]) a hsourceV
  have htestU := domain_power_probability_dirac_tests D (fun n=>(Z n).u)
    (fun n=>(Z n).continuous_u) (fun n=>(Z n).positive_u) q (fun n=>by linarith [hq n]) a hsourceU
  intro K hK hKsub haK
  obtain ⟨χ,hχ,hcompact,hsupport,hsep,hχa,M,hM0,hM,hres⟩ :=
    actual_offpole_source_remainders D hg p q hp hq hpt hqt Z hEt a hV hU ha hK haK
  have hremV : ∀ᶠn in atTop,∀ᵐy∂volume.restrict D.region,
      |(1-χ y)*(((Z n).v y)^(p n)/(∫x in D.region,((Z n).v x)^(p n)))|≤M n := by
    filter_upwards [hres] with n hn
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
    simpa only [mul_div_assoc] using (hn y hy).1
  have hremU : ∀ᶠn in atTop,∀ᵐy∂volume.restrict D.region,
      |(1-χ y)*(((Z n).u y)^(q n)/(∫x in D.region,((Z n).u x)^(q n)))|≤M n := by
    filter_upwards [hres] with n hn
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
    simpa only [mul_div_assoc] using (hn y hy).2
  have hu := compact_C1_dirac_of_residual_small D.isOpen
    (D.compact.isBounded.subset subset_closure) hg hK hKsub χ hχ hcompact hsupport hsep _ _
    (fun n=>(hdataV n).2.1) (fun n=>(hdataV n).2.2.2.2.2.1) (fun n=>(hdataV n).2.2.2.2.1)
    (fun n=>(hP n).1) (fun n=>(hP n).2.2.1.continuousOn) a a.property hχa htestV M hM
    (Eventually.of_forall hM0) hremV
  have hv := compact_C1_dirac_of_residual_small D.isOpen
    (D.compact.isBounded.subset subset_closure) hg hK hKsub χ hχ hcompact hsupport hsep _ _
    (fun n=>(hdataU n).2.1) (fun n=>(hdataU n).2.2.2.2.2.1) (fun n=>(hdataU n).2.2.2.2.1)
    (fun n=>(hP n).2.1) (fun n=>(hP n).2.2.2.1.continuousOn) a a.property hχa htestU M hM
    (Eventually.of_forall hM0) hremU
  intro ε hε
  filter_upwards [hu (ε/2) (half_pos hε),hv (ε/2) (half_pos hε)] with n hnu hnv x hx
  linarith [hnu x hx,hnv x hx]

end PlanarPDE.OwnMassGreen
