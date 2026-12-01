import TransportActualFarTailIdentity
import PaperConstructionMatchedCells
import PaperProjectionOuterErrorC1
import FiniteTailOriginalUniform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set RadialShooting
open scoped BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Matching ProjectionCell MatchingGreen ProjectionTail ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Literal other-bubble projection error is the actual radial tail minus
the same harmonic remainder. The pole is the only excluded point. -/
theorem actual_projection_outer_tail {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
    (ξ : Fin n→Plane) (z : Fin n→ℝ×ℝ) (RU RV : Fin n→Plane→ℝ)
    (j : Fin n) (x : Plane) (_hξ : ξ j∈Ω) (hne : x≠ξ j) :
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
  have hh := projection_outer_error_exact (matchedProfile p κ (z j).2 hp hq)
    (z j).1 (ξ j) (fun y=>regularPartJoint hΩ hb hgraph (y,ξ j)) (RU j) (RV j) hne
  have ht := matched_physical_tail_eq p κ (z j).2 (z j).1 hp hq (ξ j) x
  dsimp only at ht ⊢
  have hh' := hh
  simp only [projectionOuterErrorU,projectionOuterErrorV,one_div,Real.log_inv] at hh'
  change (projectionLeadingU _ _ _ _ x-RU j x)-_=_ ∧
    (projectionLeadingV _ _ _ _ x-RV j x)-_=_
  simp only [canonicalGreen]
  exact ⟨hh'.1.trans (congrArg (fun t : ℝ=>t-RU j x) ht.1),
    hh'.2.trans (congrArg (fun t : ℝ=>t-RV j x) ht.2)⟩

end PlanarArxiv.Construction
