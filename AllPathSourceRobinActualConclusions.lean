import AllPathSourceRobinActualProduct
import AllPathSourceRobinActualFlux
import AllPathSourceRobinUniformMass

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

/-- The actual general-domain product estimate supplies the former analytic premise internally. -/
theorem actual_source_mass_comparison_all_indices (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    (p q : ℕ → ℝ) (hp : ∀ n, 2 ≤ p n) (hq : ∀ n, 2 ≤ q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    (hEt : Tendsto (fun n => (2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1)))
 :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ n,
      c*solutionEnergy (Z n) ≤ (∫ x in D.region,((Z n).v x)^(p n)) ∧
      c*solutionEnergy (Z n) ≤ (∫ x in D.region,((Z n).u x)^(q n)) ∧
      (∫ x in D.region,((Z n).v x)^(p n)) ≤ B*solutionEnergy (Z n) ∧
      (∫ x in D.region,((Z n).u x)^(q n)) ≤ B*solutionEnergy (Z n) := by
  obtain ⟨C,hC,hproduct⟩ := actual_source_product_bound D hg
  exact actual_source_mass_comparison_all_indices_of_product D hg p q hp hq hpt hqt Z hEt hC
    (Eventually.of_forall (fun n=>hproduct (p n) (q n) (hp n) (hq n) (Z n)))

/-- The actual general-domain product estimate supplies the former analytic premise internally. -/
theorem actual_source_dirac_of_energy_dirac (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    (p q : ℕ → ℝ) (hp : ∀ n, 2 ≤ p n) (hq : ∀ n, 2 ≤ q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    (hEt : Tendsto (fun n => (2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1))) (a : closure D.region)
    (hV : Tendsto (fun n => domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 (diracProba a)))
    (hU : Tendsto (fun n => domainPowerClosureProbability D (Z n).u
      (Z n).continuous_u (Z n).positive_u (q n+1) (by linarith [hq n]))
      atTop (𝓝 (diracProba a)))
 :
    Tendsto (fun n => domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n) (by linarith [hp n]))
      atTop (𝓝 (diracProba a)) ∧
    Tendsto (fun n => domainPowerClosureProbability D (Z n).u
      (Z n).continuous_u (Z n).positive_u (q n) (by linarith [hq n]))
      atTop (𝓝 (diracProba a)) := by
  obtain ⟨C,hC,hproduct⟩ := actual_source_product_bound D hg
  exact actual_source_dirac_of_energy_dirac_and_product D hg p q hp hq hpt hqt Z hEt a hV hU hC
    (Eventually.of_forall (fun n=>hproduct (p n) (q n) (hp n) (hq n) (Z n)))

/-- The actual general-domain product estimate supplies the former analytic premise internally. -/
theorem actual_boundary_green_flux (D : Domain)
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
 :
    ∀ε>0,∀ᶠn in atTop,∀x∈frontier D.region,
      ‖fderivWithin ℝ (fun z=>(Z n).u z/(∫y in D.region,((Z n).v y)^(p n)))
        (closure D.region) x-canonicalSpatialDerivative D.isOpen
          (D.compact.isBounded.subset subset_closure) hg (x,a)‖<ε ∧
      ‖fderivWithin ℝ (fun z=>(Z n).v z/(∫y in D.region,((Z n).u y)^(q n)))
        (closure D.region) x-canonicalSpatialDerivative D.isOpen
          (D.compact.isBounded.subset subset_closure) hg (x,a)‖<ε := by
  obtain ⟨C,hC,hproduct⟩ := actual_source_product_bound D hg
  exact actual_boundary_green_flux_of_product D hg p q hp hq hpt hqt Z hEt a hV hU hC
    (Eventually.of_forall (fun n=>hproduct (p n) (q n) (hp n) (hq n) (Z n)))

end PlanarPDE.AllPathSourceRobin
