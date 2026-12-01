import PaperConstructionPotentials
import LinearContinuousCoupledFredholm
import LinearTestingWeightBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric MeasureTheory
open PlanarPDE.NormalizedBoundary
open RadialPower.Matching RadialPower.ProjectionCell RadialPower.Geometric
open RadialPower.ProjectionWeak RadialPower.ProjectedLinear
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The six literal properties of the already constructed projected cells.
This specification records actual H01 equations and actual closed derivatives. -/
def ActualProjectionSpec {N : ℕ} {Ω : Set E} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin N→E) (z : Fin N→ℝ×ℝ) (RU RV : Fin N→E→ℝ) : Prop :=
  ∀i,
    IsH01Poisson Ω (fun x=>(max (matchedCellV p κ hp hq ξ z i x) 0)^p)
      (matchedProjectionU ho hb hg p κ hp hq ξ z RU i) ∧
    IsH01Poisson Ω (fun x=>(max (matchedCellU p κ hp hq ξ z i x) 0)^(κ*p))
      (matchedProjectionV ho hb hg p κ hp hq ξ z RV i) ∧
    ContDiffOn ℝ 2 (matchedProjectionU ho hb hg p κ hp hq ξ z RU i) (closure Ω) ∧
    ContDiffOn ℝ 2 (matchedProjectionV ho hb hg p κ hp hq ξ z RV i) (closure Ω) ∧
    EqOn (matchedProjectionU ho hb hg p κ hp hq ξ z RU i) (fun _=>0) (frontier Ω) ∧
    EqOn (matchedProjectionV ho hb hg p κ hp hq ξ z RV i) (fun _=>0) (frontier Ω)

/-- The construction background with the original C2 geometry and genuine
Perron data. Existence/supply is a separate theorem; this data type does not
postulate an inverse, a nonlinear solution, or a construction conclusion. -/
structure ActualLinearBackground {N : ℕ} {Ω : Set E}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (k₀ k₁ ρ H Cg Cr m : ℝ) (K : Set (Fin N→E)) where
  p : ℝ
  κ : ℝ
  hκ : κ∈Icc k₀ k₁
  hp : 1<p
  hq : 1<κ*p
  ξ : Fin N→E
  hξ : ξ∈K
  z : Fin N→ℝ×ℝ
  RU : Fin N→E→ℝ
  RV : Fin N→E→ℝ
  hz : ∀j,|(z j).1|≤H ∧ |(z j).2|≤H
  hspec : ActualProjectionSpec ho hb hg p κ hp hq ξ z RU RV
  hmatch : matchingSystem p κ (canonicalRobin ho hb hg)
    (fun x y=>canonicalGreen ho hb hg (x,y)) ξ z=0
  herr : ∀i x,x∈ball (ξ i) (3*ρ) →
    |actualErrorU ho hb hg p κ ξ z i x|+|actualErrorV ho hb hg p κ ξ z i x|≤Cg*‖x-ξ i‖
  hrem : ∀i x,x∈ball (ξ i) (3*ρ) →
    |localRemainderU ho hb hg p κ hp hq ξ z RU i x|+
      |localRemainderV ho hb hg p κ hp hq ξ z RV i x|≤
        Cr*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p

namespace ActualLinearBackground
variable {N : ℕ} {Ω : Set E} {ho : IsOpen Ω} {hb : Bornology.IsBounded Ω}
  {hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ} {K : Set (Fin N→E)}

def potentialU (d : ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K) : E→ℝ :=
  projectedPotentialU ho hb hg d.p d.κ d.hp d.hq d.ξ d.z d.RV

def potentialV (d : ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K) : E→ℝ :=
  projectedPotentialV ho hb hg d.p d.κ d.hp d.hq d.ξ d.z d.RU

def testingWeight (d : ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K)
    (χ : ℝ→ℝ) (i : Fin N×Fin 2) : E→ℝ :=
  translationTestingWeight χ (Real.exp (-(d.p*concentrationRate d.κ+(d.z i.1).1))) (d.ξ i.1) i.2

abbrev Solution (d : ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K)
    (χ : ℝ→ℝ) (f g u v : E→ℝ) (c : Fin N×Fin 2→ℝ) : Prop :=
  ContinuousCoupledSolution Ω d.potentialU d.potentialV (d.testingWeight χ) f g u v c

def sumU (d : ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K) : E→ℝ :=
  fun x=>∑j,matchedProjectionU ho hb hg d.p d.κ d.hp d.hq d.ξ d.z d.RU j x

def sumV (d : ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K) : E→ℝ :=
  fun x=>∑j,matchedProjectionV ho hb hg d.p d.κ d.hp d.hq d.ξ d.z d.RV j x

theorem sum_identity (d : ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K)
    (i : Fin N) (x : E) :
    d.sumU x=matchedCellU d.p d.κ d.hp d.hq d.ξ d.z i x+
      (amplitudeU d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1)/(d.κ*d.p))*
        actualErrorU ho hb hg d.p d.κ d.ξ d.z i x+
      localRemainderU ho hb hg d.p d.κ d.hp d.hq d.ξ d.z d.RU i x ∧
    d.sumV x=matchedCellV d.p d.κ d.hp d.hq d.ξ d.z i x+
      (amplitudeV d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1)/d.p)*
        actualErrorV ho hb hg d.p d.κ d.ξ d.z i x+
      localRemainderV ho hb hg d.p d.κ d.hp d.hq d.ξ d.z d.RV i x :=
  actual_matched_sum_identity ho hb hg d.p d.κ d.hp d.hq d.ξ d.z d.RU d.RV d.hmatch i x

end ActualLinearBackground
end PlanarArxiv.Construction
