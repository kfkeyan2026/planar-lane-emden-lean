import SharpPotentialMultiplier
import PaperNonlinearActualSecondBound
import PaperNonlinearClosedBackground
import PaperSharpActualPotentialDifference
import NonlinearWeightedSize

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Metric
open scoped BigOperators BoundedContinuousFunction

open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.SharpInverse
open scoped NNReal
namespace PlanarArxiv.Construction.ActualLinearBackground
open NonlinearFixedPoint Residual ProjectedLinear ProjectionCell Geometric Matching MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}

def sharpDifferenceU (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) : closure Ω →ᵇ ℝ :=
  closedContinuousDatum hb (fun x=>d.sharpPotentialU z x-d.potentialU x)
    ((d.sharpPotentialU_continuous z).sub
      ((d.sumV_continuous.rpow_const (fun _ _=>Or.inr (by linarith [d.hp]))).const_mul d.p))

def sharpDifferenceV (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) : closure Ω →ᵇ ℝ :=
  closedContinuousDatum hb (fun x=>d.sharpPotentialV z x-d.potentialV x)
    ((d.sharpPotentialV_continuous z).sub
      ((d.sumU_continuous.rpow_const (fun _ _=>Or.inr (by linarith [d.hq]))).const_mul (d.κ*d.p)))

def sharpDifferenceOperator (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) :
    ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ]
      ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) :=
  coupledPotentialMultiplier (d.sharpDifferenceU z) (d.sharpDifferenceV z)

theorem sharpDifferenceOperator_apply (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z f:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (x:closure Ω) :
    (d.sharpDifferenceOperator z f).1 x=(d.sharpPotentialU z x-d.potentialU x)*f.2 x ∧
    (d.sharpDifferenceOperator z f).2 x=(d.sharpPotentialV z x-d.potentialV x)*f.1 x :=
  ⟨rfl,rfl⟩

theorem sharpDifferenceOperator_weighted (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) {w:E→ℝ} {D:ℝ} (hD:0 ≤ D)
    (hw:∀x∈Ω,0 < w x)
    (hd:∀x∈Ω,|d.sharpPotentialU z x-d.potentialU x|+
      |d.sharpPotentialV z x-d.potentialV x| ≤ D*w x)
    (f:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) :
    pairWeightedSize w (d.sharpDifferenceOperator z f) ≤ 2*D*‖f‖ :=
  coupledPotentialMultiplier_weighted _ _ hD hw hd f

end PlanarArxiv.Construction.ActualLinearBackground
