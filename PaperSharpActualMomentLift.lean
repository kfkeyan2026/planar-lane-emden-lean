import SharpActualMomentLift
import PaperNonlinearActualSecondBound
import PaperNonlinearClosedBackground
import SharpMomentIdentity
import PaperNonlinearMatchingScale

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Metric MeasureTheory
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.SharpInverse
open scoped NNReal
namespace PlanarArxiv.Construction
open LinearInverse ProjectedLinear ReducedEquations ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

def actualMomentLift {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)} (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (j:Fin N×Fin 2):E→ℝ:=
  momentLift (Real.exp (-(d.p*ProjectionCell.concentrationRate d.κ+(d.z j.1).1))) (d.ξ j.1) j.2

/-- A common threshold gives actual compact smooth, zero-boundary lifts
with the exact Kronecker moments of the original testing functions.
No Gram matrix or prescribed-moment premise occurs in the data. -/
theorem actual_prescribed_moment_lifts {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)} (hk₀:0 < k₀) (hk:k₀ ≤ k₁) (hρ:0 < ρ)
    {χ:ℝ→ℝ} (hone:∀s,0 ≤ s→s ≤ ρ→χ s=1) (hcut:∀s,3*ρ ≤ s→χ s=0)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))):
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      (∀j:Fin N×Fin 2,ContDiff ℝ ∞ (actualMomentLift d j) ∧
        HasCompactSupport (actualMomentLift d j) ∧
        tsupport (actualMomentLift d j)⊆Ω ∧ DeGiorgi.MemH01 (actualMomentLift d j) Ω ∧
        (∀x∈frontier Ω,actualMomentLift d j x=0) ∧
        ∀x:E,|actualMomentLift d j x|+|actualMomentLift d j x| ≤ C) ∧
      ∀i j:Fin N×Fin 2,
        (∫x in Ω,d.testingWeight χ i x*(actualMomentLift d j x+actualMomentLift d j x))=
          if i=j then 1 else 0:=by
  obtain ⟨P,hP,hscale⟩:=actual_matching_scale_inner_ball (N:=N) (hΩ:=hΩ) (hb:=hb)
    (hgraph:=hgraph) (H:=H) (Cg:=Cg) (Cr:=Cr) (m:=m) (K:=K)
    hk₀ hk hρ (show 0 < (2:ℝ) by norm_num)
  refine ⟨P,2*momentNormalization⁻¹,hP,by have :=momentNormalization_pos; positivity,?_⟩
  intro d hp
  let δ:Fin N→ℝ:=fun i=>Real.exp (-(d.p*ProjectionCell.concentrationRate d.κ+(d.z i).1))
  have hd:∀i,0 < δ i:=fun _=>Real.exp_pos _
  have hsmall:∀i,2*δ i ≤ ρ:=fun i=>by simpa only [mul_comm] using hscale d hp i
  have hi:∀i,ball (d.ξ i) ρ⊆Ω:=fun i=>
    (ball_subset_ball (by linarith : ρ ≤ 4*ρ)).trans (hinside d.ξ d.hξ i)
  refine ⟨?_,?_⟩
  · intro j
    change ContDiff ℝ ∞ (momentLift (δ j.1) (d.ξ j.1) j.2) ∧ _
    refine ⟨momentLift_contDiff _ _ _,momentLift_hasCompactSupport (hd _) _ _,
      (momentLift_support_inner (hd _) (hsmall _) _ _).trans (hi _),
      momentLift_memH01 (hd _) (hsmall _) hΩ hb (hi _) _,?_,?_⟩
    · intro x hx
      apply momentLift_zero_outside_domain (hd _) (hsmall _) (hi _) _
      simpa only [hΩ.interior_eq] using hx.2
    · intro x
      have hh:=momentLift_bound (δ j.1) (d.ξ j.1) x j.2
      change |momentLift (δ j.1) (d.ξ j.1) j.2 x|+|momentLift (δ j.1) (d.ξ j.1) j.2 x| ≤ _
      linarith
  · intro i j
    exact physical_prescribed_moment hρ hone hcut δ hd hsmall d.ξ hi (hsep d.ξ d.hξ) i j

end PlanarArxiv.Construction
