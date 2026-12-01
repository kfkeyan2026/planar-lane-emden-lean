import AllPathSourceRobinBoundaryFlux
import AllPathSourceRobinProbabilityTests
import AllPathSourceRobinActualRemainder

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

/-- Both actual normalized PDE solutions converge in boundary gradient to
the same actual Green pole. Energy concentration, the PDE, and the separate
global Pohozaev product estimate supply every source and residual premise. -/
theorem actual_boundary_green_flux_of_product (D : Domain)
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
    {C : ℝ} (hC : 0<C)
    (hproduct : ∀ᶠn in atTop,(1/(p n+1)+1/(q n+1))*solutionEnergy (Z n)≤
      C*(∫x in D.region,((Z n).v x)^(p n))*(∫x in D.region,((Z n).u x)^(q n))) :
    ∀ε>0,∀ᶠn in atTop,∀x∈frontier D.region,
      ‖fderivWithin ℝ (fun z=>(Z n).u z/(∫y in D.region,((Z n).v y)^(p n)))
        (closure D.region) x-canonicalSpatialDerivative D.isOpen
          (D.compact.isBounded.subset subset_closure) hg (x,a)‖<ε ∧
      ‖fderivWithin ℝ (fun z=>(Z n).v z/(∫y in D.region,((Z n).u y)^(q n)))
        (closure D.region) x-canonicalSpatialDerivative D.isOpen
          (D.compact.isBounded.subset subset_closure) hg (x,a)‖<ε := by
  have hg2 : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x := by
    intro x hx
    obtain ⟨e,b,ψ,I,W,c,hW,hI,hψ,hc,hG,hx,hΩ⟩ := hg x hx
    exact ⟨e,b,ψ,I,W,c,hW,hI,hψ.of_le (by norm_num),hc,hG,hx,hΩ⟩
  obtain ⟨_δ,_γ,_hδ,_hγ,_χ,_hχ,_hcompact,_hsupport,_hvalues,_hone,hsource⟩ :=
    actual_normalized_source_cutoff_data D hg2
  obtain ⟨χ,hχ,hcompact,hsupport,_hvalues,hrem⟩ := actual_normalized_source_remainders D hg
  obtain ⟨M,hM0,hM,hres⟩ := hrem p q hp hq hpt hqt Z hEt C hC hproduct
  have hdataV (n : ℕ) := hsource (p n) (q n) (hp n) (hq n) (Z n) (Z n).v (Or.inr rfl) (p n) (by linarith [hp n])
  have hdataU (n : ℕ) := hsource (p n) (q n) (hp n) (hq n) (Z n) (Z n).u (Or.inl rfl) (q n) (by linarith [hq n])
  have hP (n : ℕ) := actual_solution_rescaled_poisson D hg (hp n) (hq n) (Z n)
    (∫y in D.region,((Z n).v y)^(p n)) (∫y in D.region,((Z n).u y)^(q n))
  obtain ⟨hsourceV,hsourceU⟩ := actual_source_dirac_of_energy_dirac_and_product D hg
    p q hp hq hpt hqt Z hEt a hV hU hC hproduct
  have htestV := domain_power_probability_dirac_tests D (fun n=>(Z n).v)
    (fun n=>(Z n).continuous_v) (fun n=>(Z n).positive_v) p (fun n=>by linarith [hp n]) a hsourceV
  have htestU := domain_power_probability_dirac_tests D (fun n=>(Z n).u)
    (fun n=>(Z n).continuous_u) (fun n=>(Z n).positive_u) q (fun n=>by linarith [hq n]) a hsourceU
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
  have hu := boundary_gradient_dirac_of_residual_small D.isOpen
    (D.compact.isBounded.subset subset_closure) hg χ hχ hcompact hsupport _ _
    (fun n=>(hdataV n).2.1) (fun n=>(hdataV n).2.2.2.2.2.1) (fun n=>(hdataV n).2.2.2.2.1)
    (fun n=>(hP n).1) (fun n=>(hP n).2.2.1.continuousOn) a a.property htestV M hM
    (Eventually.of_forall hM0) hremV
  have hv := boundary_gradient_dirac_of_residual_small D.isOpen
    (D.compact.isBounded.subset subset_closure) hg χ hχ hcompact hsupport _ _
    (fun n=>(hdataU n).2.1) (fun n=>(hdataU n).2.2.2.2.2.1) (fun n=>(hdataU n).2.2.2.2.1)
    (fun n=>(hP n).2.1) (fun n=>(hP n).2.2.2.1.continuousOn) a a.property htestU M hM
    (Eventually.of_forall hM0) hremU
  intro ε hε
  filter_upwards [hu ε hε,hv ε hε] with n hnu hnv x hx
  exact ⟨hnu x hx,hnv x hx⟩

end PlanarPDE.AllPathSourceRobin
