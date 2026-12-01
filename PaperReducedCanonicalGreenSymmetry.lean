import PaperConstructionMatching
import PaperPerronSymmetry
import ReducedKernelReciprocitySymmetry
import PaperReducedInteractionDifferentiation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations
namespace PlanarArxiv.Construction
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge

/-- Symmetry of the actual canonical Dirichlet Green kernel is derived
from the actual variational equations, not assumed. -/
theorem actual_canonicalGreen_symmetric {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {x y:E} (hx:x∈Ω) (hy:y∈Ω) :
    canonicalGreen hΩ hb hg (x,y)=canonicalGreen hΩ hb hg (y,x) := by
  let D : PlanarPDE.Domain := ⟨Ω,hΩ,hb.isCompact_closure,⟨x,hx⟩⟩
  calc
    _ = Perron.green D hg x y := canonicalGreen_eq_actual D hg hy x
    _ = Perron.green D hg y x := Perron.green_symmetric D hg hx hy
    _ = _ := (canonicalGreen_eq_actual D hg hx y).symm


theorem actual_regularPartJoint_symmetric {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {x y:E} (hx:x∈Ω) (hy:y∈Ω) :
    regularPartJoint hΩ hb hg (x,y)=regularPartJoint hΩ hb hg (y,x) := by
  have he:=actual_canonicalGreen_symmetric hΩ hb hg hx hy
  unfold canonicalGreen at he
  rw [norm_sub_rev y x] at he
  linarith

/-- The original Robin function has twice the first-variable derivative
of the actual regular part on the diagonal. -/
theorem actual_canonicalRobin_derivative {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {x:E} (hx:x∈Ω) :
    fderiv ℝ (canonicalRobin hΩ hb hg) x=
      (2:ℝ) • fderiv ℝ (fun y=>regularPartJoint hΩ hb hg (y,x)) x :=
  reduced_symmetric_diagonal_derivative hΩ (regularPartJoint_contDiffOn_one hΩ hb hg)
    (fun _ hx _ hy=>actual_regularPartJoint_symmetric hΩ hb hg hx hy) hx

theorem actual_canonical_interaction_gradient {N:ℕ} {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (ξ:Fin N→E) (hξ:∀j,ξ j∈Ω) (hinj:Function.Injective ξ) (i:Fin N) :
    canonicalInteractionGradient hΩ hb hg ξ i=
      (-2:ℝ) • DeGiorgi.smoothGradField (canonicalLocalRegularPart hΩ hb hg ξ i) (ξ i) :=
  canonical_interaction_gradient_of_symmetry hΩ hb hg
    (fun _ hx _ hy=>actual_regularPartJoint_symmetric hΩ hb hg hx hy)
    (fun _ hx _ hy=>actual_canonicalGreen_symmetric hΩ hb hg hx hy) ξ hξ hinj i

/-- The true fixed-circle cross stress equals the true center gradient
of the full manuscript interaction energy, with its exact sign and factor. -/
theorem actual_canonical_green_interaction_stress {N:ℕ} {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {ρ:ℝ} (hρ:0<ρ) (ξ:Fin N→E)
    (hinside:∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (i:Fin N) (cu cv:ℝ) :
    circleStressFlux (ξ i) (3*ρ)
      (DeGiorgi.smoothGradField (fun x=>cu*canonicalGreenSum hΩ hb hg ξ x))
      (DeGiorgi.smoothGradField (fun x=>cv*canonicalGreenSum hΩ hb hg ξ x))=
      (cu*cv) • canonicalInteractionGradient hΩ hb hg ξ i := by
  have hξ (j:Fin N):ξ j∈Ω:=hinside j (mem_ball_self (by positivity))
  have hinj:Function.Injective ξ:=by
    intro j k he
    by_contra hne
    exact Set.disjoint_left.mp (hsep j k hne) (mem_ball_self (by positivity))
      (he ▸ mem_ball_self (by positivity))
  rw [canonical_green_fixed_circle_stress hΩ hb hg hρ ξ hinside hsep i cu cv,
    actual_canonical_interaction_gradient hΩ hb hg ξ hξ hinj i,smul_smul]
  congr 1
  ring

end PlanarArxiv.Construction
