import AllPathSourceRobinActualConclusions
import AllPathSourceRobinActualStressIdentity
import AllPathSourceRobinStressFluxLimit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.AllPathSourceRobin
open CommonConcentration NormalizedBoundary LeastEnergy.Actual
open RadialPower.SignedGreen RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- The actual normalized Pohozaev energy ratio converges to the actual
Green boundary stress, for the same domain-selected Gauss functional. -/
theorem actual_normalized_radial_stress_limit (D : Domain) (Γ : BoundaryGaussFunctional D)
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

    (ha : (a:Plane)∈D.region) (ξ : Plane) :
    Tendsto (fun n=>2*((1/(p n+1)+1/(q n+1))*solutionEnergy (Z n))/
      ((∫x in D.region,((Z n).v x)^(p n))*(∫x in D.region,((Z n).u x)^(q n))))
      atTop (𝓝 (Γ.flux (fun x=>covectorStress
        (canonicalSpatialDerivative D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,a))
        (canonicalSpatialDerivative D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,a)) (x-ξ)))) := by
  let α := fun n=>∫x in D.region,((Z n).v x)^(p n)
  let β := fun n=>∫x in D.region,((Z n).u x)^(q n)
  let L := fun n x=>fderivWithin ℝ (fun y=>(Z n).u y/α n) (closure D.region) x
  let M := fun n x=>fderivWithin ℝ (fun y=>(Z n).v y/β n) (closure D.region) x
  let N := fun x=>canonicalSpatialDerivative D.isOpen
    (D.compact.isBounded.subset subset_closure) hg (x,a)
  have hud := finite_C4_uniqueDiffOn_closure D.isOpen
    (D.compact.isBounded.subset subset_closure) hg
  have hL (n : ℕ) : ContinuousOn (L n) (frontier D.region) := by
    have hh := (actual_solution_rescaled_poisson D hg (hp n) (hq n) (Z n) (α n) (β n)).2.2.1
    exact (hh.continuousOn_fderivWithin hud (by norm_num)).mono frontier_subset_closure
  have hM (n : ℕ) : ContinuousOn (M n) (frontier D.region) := by
    have hh := (actual_solution_rescaled_poisson D hg (hp n) (hq n) (Z n) (α n) (β n)).2.2.2.1
    exact (hh.continuousOn_fderivWithin hud (by norm_num)).mono frontier_subset_closure
  have hN : ContinuousOn N (frontier D.region) := by
    apply (canonicalSpatialDerivative_continuous_closed_off_diagonal D.isOpen
      (D.compact.isBounded.subset subset_closure) hg).comp
      (continuousOn_id.prodMk continuousOn_const)
    intro x hx
    refine ⟨frontier_subset_closure hx,ha,?_⟩
    intro he
    change x=(a:Plane) at he
    have hnot := (D.isOpen.frontier_eq ▸ hx).2
    apply hnot
    rwa [he]
  have ht := actual_boundary_green_flux D hg p q hp hq hpt hqt Z hEt a hV hU
  have hlim := boundary_covector_stress_flux_tendsto D Γ L M N (fun x=>x-ξ)
    hL hM hN (continuousOn_id.sub continuousOn_const) ht
  apply hlim.congr
  intro n
  exact actual_normalized_radial_stress_flux_identity D hg Γ (hp n) (hq n) (Z n) ξ (α n) (β n)

end PlanarPDE.AllPathSourceRobin
