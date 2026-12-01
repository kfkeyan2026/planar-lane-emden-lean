import AllPathSourceRobinActualCriticalPoint
import AllPathSourceRobinPeakProduct
import CommonConcentrationOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.AllPathSourceRobin
open CommonConcentration NormalizedBoundary LeastEnergy.Actual
open RadialPower.SignedGreen RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- All conclusions of the source-concentration/Robin proposition for one
and the same given positive-exponent original PDE sequence. The boundary conclusion is
the stronger uniform convergence of the full closed spatial derivative. -/
structure SourceRobinPositiveConclusions (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (Z : ∀n,Solution D (p n) (q n)) (a : closure D.region) : Prop where
  mass_comparison : ∃c C : ℝ,0<c ∧ 0<C ∧ ∀n,
    c*solutionEnergy (Z n) ≤ (∫x in D.region,((Z n).v x)^(p n)) ∧
    c*solutionEnergy (Z n) ≤ (∫x in D.region,((Z n).u x)^(q n)) ∧
    (∫x in D.region,((Z n).v x)^(p n)) ≤ C*solutionEnergy (Z n) ∧
    (∫x in D.region,((Z n).u x)^(q n)) ≤ C*solutionEnergy (Z n)
  source_v : Tendsto (fun n=>domainPowerClosureProbability D (Z n).v
    (Z n).continuous_v (Z n).positive_v (p n) (by linarith [hp n])) atTop (𝓝 (diracProba a))
  source_u : Tendsto (fun n=>domainPowerClosureProbability D (Z n).u
    (Z n).continuous_u (Z n).positive_u (q n) (by linarith [hq n])) atTop (𝓝 (diracProba a))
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


end PlanarPDE.AllPathSourceRobin

