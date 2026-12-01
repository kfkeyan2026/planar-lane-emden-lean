import TubeUniquenessArchonEnlargedBall
import PaperUniqueReducedZeroFamilyAPI
import PaperReducedActualForceZero

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeUniqueness
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionCell ProjectionWeak TransportCorrection ReducedEquations
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Zero multipliers in the same chosen correction give an actual zero
of the same ambient reduced force, via the literal force identity. -/
theorem chosen_family_force_zero_of_multipliers {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η Ccorr C p : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    (hρ : 0 < ρ) (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠs in 𝓝 (0 : ℝ),χ s=1) (hcut : ∀s,2*ρ ≤ s → χ s=0)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (A : ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K)
    (κ : Icc k₀ k₁) (ξ : K) (hc : (A.a (κ,ξ)).c=0) : A.ambientForce κ ξ=0 := by
  have hf (i : Fin N) : nonlinearForce (A.d (κ,ξ)).p ((A.d (κ,ξ)).κ*(A.d (κ,ξ)).p)
      (fun x=>(A.d (κ,ξ)).sumU x+(A.a (κ,ξ)).φ x)
      (fun x=>(A.d (κ,ξ)).sumV x+(A.a (κ,ξ)).ψ x) ((A.d (κ,ξ)).ξ i) (3*ρ)=0 := by
    rw [actual_nonlinear_force_multiplier hρ hχ hnear hcut
      (hinside _ (A.d (κ,ξ)).hξ) (hsep _ (A.d (κ,ξ)).hξ) (A.a (κ,ξ)) i]
    simp only [hc,Pi.zero_apply,zero_smul,Finset.sum_const_zero,neg_zero]
  rw [←A.normalizedForce_eq_ambientForce]
  funext i
  change (p^2/(canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ)) •
    nonlinearForce p ((κ : ℝ)*p)
      (fun x=>(A.d (κ,ξ)).sumU x+(A.a (κ,ξ)).φ x)
      (fun x=>(A.d (κ,ξ)).sumV x+(A.a (κ,ξ)).ψ x) ((ξ : Fin N → E) i) (3*ρ)=0
  have hf' := hf i
  rw [A.hdp,A.hdk,A.hdx] at hf'
  rw [hf',smul_zero]

end PlanarArxiv.Construction
