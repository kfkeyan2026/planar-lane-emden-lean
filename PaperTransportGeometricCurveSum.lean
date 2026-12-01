import PaperTransportGreenKernelCurves
import GeometricErrorBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Matching Matching.C1Algebra MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Product differentiation of the literal finite geometric error. Each
kernel is centered before differentiation, so both product-rule terms retain
the same spatial distance. -/
theorem geometricError_curve_bound {n : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (A b : ℝ → Fin n → ℝ) (ξ v : Fin n → E) (i : Fin n) (x : E)
    {D M : ℝ}
    (hmass : BoundAt (fun t => b t i) 0 D)
    (hcoef : ∀ j, BoundAt (fun t => A t j/A t i*b t j) 0 D)
    (hkernel : ∀ j, BoundAt (fun t : ℝ =>
      localInteractionKernel hΩ hb hgraph i j (x+t • v i,ξ j+t • v j)-
      localInteractionKernel hΩ hb hgraph i j (ξ i+t • v i,ξ j+t • v j)) 0 (M*‖x-ξ i‖)) :
    BoundAt (fun t : ℝ => geometricError (A t) (b t)
      (fun x y => regularPartJoint hΩ hb hgraph (x,y))
      (fun x y => canonicalGreen hΩ hb hgraph (x,y))
      (canonicalRobin hΩ hb hgraph) (ξ+t • v) i (x+t • v i))
      0 ((n:ℝ)*(4*Real.pi*D*M)*‖x-ξ i‖) := by
  classical
  let c : Fin n → ℝ → ℝ := fun j t => 2*Real.pi*(if j=i then -b t i else A t j/A t i*b t j)
  let k : Fin n → ℝ → ℝ := fun j t =>
    localInteractionKernel hΩ hb hgraph i j (x+t • v i,ξ j+t • v j)-
    localInteractionKernel hΩ hb hgraph i j (ξ i+t • v i,ξ j+t • v j)
  have hc : ∀ j, BoundAt (c j) 0 (2*Real.pi*D) := by
    intro j
    by_cases hj : j=i
    · simpa only [c,if_pos hj,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)] using
        boundAt_const_mul (2*Real.pi) (boundAt_neg hmass)
    · simpa only [c,if_neg hj,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)] using
        boundAt_const_mul (2*Real.pi) (hcoef j)
  have hs := boundAt_sum Finset.univ (fun j t => c j t*k j t)
    (fun _ => 2*(2*Real.pi*D)*(M*‖x-ξ i‖)) 0
    (fun j _ => boundAt_mul (hc j) (hkernel j))
  have he : (fun t : ℝ => geometricError (A t) (b t)
      (fun x y => regularPartJoint hΩ hb hgraph (x,y))
      (fun x y => canonicalGreen hΩ hb hgraph (x,y))
      (canonicalRobin hΩ hb hgraph) (ξ+t • v) i (x+t • v i)) =
      (fun t : ℝ => ∑ j : Fin n, c j t*k j t) := by
    funext t
    rw [geometricError_eq_centeredSum (A t) (b t)
      (fun x y => regularPartJoint hΩ hb hgraph (x,y))
      (fun x y => canonicalGreen hΩ hb hgraph (x,y))
      (canonicalRobin hΩ hb hgraph) (ξ+t • v) i rfl]
    unfold centeredSum
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j=i
    · subst j
      simp [c,k,localInteractionKernel]
    · simp only [c,k,localInteractionKernel,if_neg hj,if_neg (Ne.symm hj),Pi.add_apply,Pi.smul_apply]
  rw [he]
  convert hs using 1
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end PlanarArxiv.Construction
