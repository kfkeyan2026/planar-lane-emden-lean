import GeometricMatchedIdentity
import ProjectionOuterErrorC1
import FiniteTailOriginalUniform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set RadialShooting
open scoped BigOperators
namespace RadialPower.Geometric
open Matching ProjectionCell MatchingGreen ProjectionTail ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem matched_physical_tail_eq (p κ t ell : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ x : Plane) :
    let L := p*concentrationRate κ+ell
    let s := massRatioParameter globalSolution κ+t/p
    let r := Real.exp L*‖x-ξ‖
    physicalRemainderU (matchedProfile p κ t hp hq) ell ξ x =
      (amplitudeU p (κ*p) L/(κ*p))*originalValueTailU (p,(κ,s)) r ∧
    physicalRemainderV (matchedProfile p κ t hp hq) ell ξ x =
      (amplitudeV p (κ*p) L/p)*originalValueTailV (p,(κ,s)) r := by
  dsimp only
  have h := original_tail_maps_eq_actual p κ (massRatioParameter globalSolution κ+t/p) hp hq
    (Real.exp (p*concentrationRate κ+ell)*‖x-ξ‖)
  have hr : ‖x-ξ‖/Real.exp (-(p*concentrationRate κ+ell)) =
      Real.exp (p*concentrationRate κ+ell)*‖x-ξ‖ := by
    rw [Real.exp_neg,div_inv_eq_mul,mul_comm]
  simp only [physicalRemainderU,physicalRemainderV,hr,logTailRemainder,matchedProfile]
  exact ⟨congrArg (fun v : ℝ => amplitudeU p (κ*p) (p*concentrationRate κ+ell)/(κ*p)*v) h.1.symm,
    congrArg (fun v : ℝ => amplitudeV p (κ*p) (p*concentrationRate κ+ell)/p*v) h.2.1.symm⟩

/-- Literal other-bubble projection error is the actual radial tail minus
the same harmonic remainder. The pole is the only excluded point. -/
theorem actual_projection_outer_tail {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n→Plane) (z : Fin n→ℝ×ℝ) (RU RV : Fin n→Plane→ℝ)
    (j : Fin n) (x : Plane) (hξ : ξ j∈Ω) (hne : x≠ξ j) :
    let L := p*concentrationRate κ+(z j).1
    let s := massRatioParameter globalSolution κ+(z j).2/p
    let r := Real.exp L*‖x-ξ j‖
    matchedProjectionU hΩ hb hgraph p κ hp hq ξ z RU j x-
      (2*Real.pi*amplitudeU p (κ*p) L*massA (matchedProfile p κ (z j).2 hp hq)/(κ*p))*
        canonicalGreen hΩ hb hgraph (x,ξ j) =
      (amplitudeU p (κ*p) L/(κ*p))*originalValueTailU (p,(κ,s)) r-RU j x ∧
    matchedProjectionV hΩ hb hgraph p κ hp hq ξ z RV j x-
      (2*Real.pi*amplitudeV p (κ*p) L*massB (matchedProfile p κ (z j).2 hp hq)/p)*
        canonicalGreen hΩ hb hgraph (x,ξ j) =
      (amplitudeV p (κ*p) L/p)*originalValueTailV (p,(κ,s)) r-RV j x := by
  have hh := projection_leading_green_exact hΩ hb hgraph
    (matchedProfile p κ (z j).2 hp hq) (z j).1 (ξ j) hξ hne
  have ht := matched_physical_tail_eq p κ (z j).2 (z j).1 hp hq (ξ j) x
  dsimp only at hh ht ⊢
  simp only [matchedProjectionU,matchedProjectionV,
    regularPartJoint_eq_greenRegularPart hΩ hb hgraph hξ,
    canonical_matching_green_eq hΩ hb hgraph hξ]
  constructor <;> linarith [hh.1,hh.2,ht.1,ht.2]

end RadialPower.Geometric
