import FirstCorrectionCanonicalTaylor
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperCenterFirstKernelQuadratic
import CenterFirstQuadraticAlgebra
import PaperRefinedInteractionKernels

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The full native configuration gradient has a genuine quadratic Taylor
remainder at every admissible configuration. This is geometric data only;
the constants precede all finite-exponent solution parameters. -/
theorem canonicalInteractionGradient_quadratic {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ξ:Fin N→E}
    (hξ:ξ∈admissibleConfigurations N Ω) :
    QuadraticTaylorAt (canonicalInteractionGradient hΩ hb hg) ξ := by
  classical
  let :CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  let R:=fun β:Fin N→E=>fun i=>DeGiorgi.smoothGradField (canonicalRobin hΩ hb hg) (β i)
  let G:=fun i j (β:Fin N→E)=>(2:ℝ) • canonicalOffDiagonalGradient hΩ hb hg β i j
  have hRq (i:Fin N):QuadraticTaylorAt (fun β=>R β i) ξ:=
    QuadraticTaylorAt.precomp (a := ξ) (ContinuousLinearMap.proj i : (Fin N→E)→L[ℝ]E)
      (canonicalRobin_gradient_quadratic hΩ hb hg hholder hα₀ hα₀1 (hξ.1 i))
      ((canonicalRobin_smoothGrad_contDiffAt hΩ hb hg hholder hα₀ hα₀1 (hξ.1 i)).differentiableAt (by norm_num))
  have hRd (i:Fin N):DifferentiableAt ℝ (fun β=>R β i) ξ:=
    ((canonicalRobin_smoothGrad_contDiffAt hΩ hb hg hholder hα₀ hα₀1 (hξ.1 i)).comp (f := fun β:Fin N→E=>β i) ξ
      (contDiff_apply ℝ E i).contDiffAt).differentiableAt (by norm_num)
  have hGd (i j:Fin N) (hij:i≠j):DifferentiableAt ℝ (G i j) ξ:=
    ((canonicalOffDiagonalGradient_contDiffAt hΩ hb hg hholder hα₀ hα₀1 hξ hij).const_smul (2:ℝ)).differentiableAt (by norm_num)
  have hGq (i j:Fin N) (hij:i≠j):QuadraticTaylorAt (G i j) ξ:=by
    let T:(Fin N→E)→L[ℝ]E×E:=(ContinuousLinearMap.proj j).prod (ContinuousLinearMap.proj i)
    have hq:=canonicalGreen_gradient_quadratic hΩ hb hg hholder hα₀ hα₀1 (hξ.1 j) (hξ.1 i) (hξ.2 i j hij)
    have hm : (ξ j,ξ i) ∈ greenGradientDomain Ω := ⟨hξ.1 j,hξ.1 i,hξ.2 i j hij⟩
    have hd:=((canonicalGreen_smoothGradField_joint_contDiffOn_one hΩ hb hg hholder hα₀ hα₀1).contDiffAt
      ((greenGradientDomain_isOpen hΩ).mem_nhds hm)).differentiableAt (by norm_num)
    have ht:QuadraticTaylorAt (fun β=>canonicalOffDiagonalGradient hΩ hb hg β i j) ξ:=
      QuadraticTaylorAt.precomp (a := ξ) T hq hd
    exact ht.postcomp ((canonicalOffDiagonalGradient_contDiffAt hΩ hb hg hholder hα₀ hα₀1 hξ hij).differentiableAt
      (by norm_num)) ((2:ℝ) • ContinuousLinearMap.id ℝ E)
  let F:=fun β:Fin N→E=>fun i=>R β i-∑j∈Finset.univ.erase i,G i j β
  have hFq (i:Fin N):QuadraticTaylorAt (fun β=>F β i) ξ:=by
    have hs:=QuadraticTaylorAt.finite_sum (Finset.univ.erase i) (G i)
      (fun j hj=>hGq i j (Finset.ne_of_mem_erase hj).symm)
      (fun j hj=>hGd i j (Finset.ne_of_mem_erase hj).symm)
    exact (hRq i).sub hs (hRd i) (DifferentiableAt.fun_sum (u := Finset.univ.erase i) (A := G i)
      (fun j hj=>hGd i j (Finset.ne_of_mem_erase hj).symm))
  have hFd (i:Fin N):DifferentiableAt ℝ (fun β=>F β i) ξ:=
    (hRd i).sub (DifferentiableAt.fun_sum (u := Finset.univ.erase i) (A := G i)
      (fun j hj=>hGd i j (Finset.ne_of_mem_erase hj).symm))
  have hf:=QuadraticTaylorAt.pi (fun i β=>F β i) hFq hFd
  apply hf.congr
  filter_upwards [(admissibleConfigurations_isOpen hΩ).mem_nhds hξ] with β hβ
  funext i
  exact canonical_interaction_gradient_explicit hΩ hb hg hβ i

theorem canonicalInteractionGradient_local_quadratic {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ξ:Fin N→E}
    (hξ:ξ∈admissibleConfigurations N Ω) :
    ∃r C:ℝ,0<r ∧0<C ∧∀β∈ball ξ r,
      ‖canonicalInteractionGradient hΩ hb hg β-canonicalInteractionGradient hΩ hb hg ξ-
        fderiv ℝ (canonicalInteractionGradient hΩ hb hg) ξ (β-ξ)‖ ≤ C*‖β-ξ‖^2 :=
  (canonicalInteractionGradient_quadratic hΩ hb hg hholder hα₀ hα₀1 hξ).exists_ball

end PlanarArxiv.Construction


