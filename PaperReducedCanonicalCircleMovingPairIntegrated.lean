import ReducedCanonicalCircleMovingPairIntegrated
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedCanonicalCircleAllAnglesIntegrated

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge ReducedC1
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Every individual Green value/gradient pair on the actual moving circle
has a genuine curve derivative, uniformly for all unit configuration
directions and all angles, before any finite summation. -/
theorem canonicalIndividualCirclePair_uniform_moving_jets
    {N:ℕ} {Ω:Set E} [CompactSpace (closure Ω)]
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ρ:ℝ} (hρ:0<ρ)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃M:ℝ,0<M ∧ ∀ξ∈K,∀i j:Fin N,∀θ:ℝ,∀v:Fin N→E,‖v‖≤1 →
      let g := fun t:ℝ => canonicalIndividualCirclePair hΩ hb hg ρ i j (ξ+t • v) θ
      HasDerivAt g (deriv g 0) 0 ∧ ‖g 0‖+‖deriv g 0‖≤M := by
  obtain ⟨M,hM,hbound⟩ := canonicalIndividualCirclePair_uniform_all_angles
    hΩ hb hg hholder hα₀ hα₀1 hρ hK hinside hsep
  refine ⟨M,hM,?_⟩
  intro ξ hξ i j θ v hv g
  let F := fun z:(Fin N→E)×ℝ => canonicalIndividualCirclePair hΩ hb hg ρ i j z.1 z.2
  let D := movingParameterDerivative F (ξ,θ)
  have hd := (canonicalIndividualCirclePair_parameter_jets hΩ hb hg hholder hα₀ hα₀1 hρ hinside hsep i j).2.2 ξ hξ θ
  have hline : HasDerivAt (fun t:ℝ => ξ+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add ξ
  have hd' : HasDerivAt g (D v) 0 := by
    have he : ξ+(0:ℝ) • v=ξ := by simp
    rw [← he] at hd
    simpa only [g,D,F,Function.comp_def,he] using hd.comp_hasDerivAt 0 hline
  refine ⟨hd'.differentiableAt.hasDerivAt,?_⟩
  rw [hd'.deriv]
  have hval : ‖F (ξ,θ)‖ ≤ |(F (ξ,θ)).1|+‖(F (ξ,θ)).2‖ := by
    simpa only [Prod.norm_def,Real.norm_eq_abs] using
      max_le (le_add_of_nonneg_right (norm_nonneg (F (ξ,θ)).2))
        (le_add_of_nonneg_left (abs_nonneg (F (ξ,θ)).1))
  have hf : ‖(D v).1‖ ≤ ‖(ContinuousLinearMap.fst ℝ ℝ E).comp D‖ :=
    ((ContinuousLinearMap.fst ℝ ℝ E).comp D).le_opNorm v |>.trans
      (by simpa using mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have hs : ‖(D v).2‖ ≤ ‖(ContinuousLinearMap.snd ℝ ℝ E).comp D‖ :=
    ((ContinuousLinearMap.snd ℝ ℝ E).comp D).le_opNorm v |>.trans
      (by simpa using mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have hder : ‖D v‖ ≤ ‖(ContinuousLinearMap.fst ℝ ℝ E).comp D‖+
      ‖(ContinuousLinearMap.snd ℝ ℝ E).comp D‖ := by
    exact max_le (hf.trans (le_add_of_nonneg_right (norm_nonneg _)))
      (hs.trans (le_add_of_nonneg_left (norm_nonneg _)))
  have hb' := hbound i j ξ hξ θ
  dsimp only [g]
  simp only [zero_smul,add_zero]
  change ‖F (ξ,θ)‖+‖D v‖≤M
  change |(F (ξ,θ)).1|+‖(F (ξ,θ)).2‖+
    ‖(ContinuousLinearMap.fst ℝ ℝ E).comp D‖+
    ‖(ContinuousLinearMap.snd ℝ ℝ E).comp D‖≤M at hb'
  linarith

end PlanarArxiv.Construction
