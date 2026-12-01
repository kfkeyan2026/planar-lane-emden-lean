import LinearActualHomogeneousKernel
import LinearContinuousCoupledFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Metric MeasureTheory Function RadialShooting
open scoped Topology BigOperators BoundedContinuousFunction
namespace RadialPower.LinearInverse
open ProjectedLinear ProjectionCell Residual Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Only the original geometric and projected-cell data, before choosing
any forcing, unknown pair or multiplier. -/
structure ActualLinearBackground {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (k₀ k₁ ρ H Cg Cr m:ℝ) (K:Set (Fin N→E)) where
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
  hspec : ActualProjectionSpec hΩ hb hgraph p κ hp hq ξ z RU RV
  hmatch : matchingSystem p κ (canonicalRobin hΩ hb hgraph)
    (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) ξ z=0
  herr : ∀i x,x∈ball (ξ i) (3*ρ)→
    |actualErrorU hΩ hb hgraph p κ ξ z i x|+
    |actualErrorV hΩ hb hgraph p κ ξ z i x|≤Cg*‖x-ξ i‖
  hrem : ∀i x,x∈ball (ξ i) (3*ρ)→
    |localRemainderU hΩ hb hgraph p κ hp hq ξ z RU i x|+
    |localRemainderV hΩ hb hgraph p κ hp hq ξ z RV i x|≤
      Cr*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p

namespace ActualLinearBackground
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}

def potentialU (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) : E→ℝ :=
  projectedPotentialU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV
def potentialV (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) : E→ℝ :=
  projectedPotentialV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU
def testingWeight (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (χ:ℝ→ℝ) (i:Fin N×Fin 2) : E→ℝ :=
  translationTestingWeight χ (Real.exp (-(d.p*concentrationRate d.κ+(d.z i.1).1))) (d.ξ i.1) i.2

abbrev Solution (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (χ:ℝ→ℝ) (f g u v:E→ℝ) (c:Fin N×Fin 2→ℝ) : Prop :=
  ContinuousCoupledSolution Ω d.potentialU d.potentialV (d.testingWeight χ) f g u v c

def toC1Data (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (χ:ℝ→ℝ) (f g u v:E→ℝ) (c:Fin N×Fin 2→ℝ)
    (hf:ContinuousOn f (closure Ω)) (hg:ContinuousOn g (closure Ω))
    (hf1:ContDiffOn ℝ 1 f Ω) (hg1:ContDiffOn ℝ 1 g Ω)
    (hs:d.Solution χ f g u v c) : ActualC1LinearData hΩ hb hgraph k₀ k₁ ρ H Cg Cr m χ K where
  p:=d.p
  κ:=d.κ
  hκ:=d.hκ
  hp:=d.hp
  hq:=d.hq
  ξ:=d.ξ
  hξ:=d.hξ
  z:=d.z
  RU:=d.RU
  RV:=d.RV
  hz:=d.hz
  hspec:=d.hspec
  hmatch:=d.hmatch
  herr:=d.herr
  hrem:=d.hrem
  u:=u
  v:=v
  f:=f
  g:=g
  c:=c
  hu:=hs.hu
  hv:=hs.hv
  hf:=hf
  hg:=hg
  hf1:=hf1
  hg1:=hg1
  hPu:=hs.hPu
  hPv:=hs.hPv
  horth:=fun i j=>hs.horth (i,j)

end ActualLinearBackground

end RadialPower.LinearInverse
