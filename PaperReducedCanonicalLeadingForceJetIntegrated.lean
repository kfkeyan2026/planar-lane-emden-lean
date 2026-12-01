import ReducedCanonicalLeadingForceJetIntegrated
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedCanonicalBackgroundForceErrorIntegrated
import PaperReducedCanonicalCircleAllAnglesIntegrated
import ReducedCanonicalOuterCoefficientBounds

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge ReducedC1
local notation "E" => EuclideanSpace ℝ (Fin 2)

def canonicalLeadingForceCircleJet {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x) (ρ cu cv:ℝ) (i:Fin N)
    (ξ:Fin N→E) (θ:ℝ) : ForceCircleJet :=
  actualForceCircleJet (fun β:Fin N→E=>β i) (3*ρ)
    (fun β x=>cu*canonicalGreenSum hΩ hb hg β x)
    (fun β x=>cv*canonicalGreenSum hΩ hb hg β x) ξ θ

theorem canonicalLeadingForceCircleJet_snd {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x) (ρ cu cv:ℝ) (i:Fin N)
    (ξ:Fin N→E) (θ:ℝ) :
    (canonicalLeadingForceCircleJet hΩ hb hg ρ cu cv i ξ θ).2=
      canonicalCircleGradientPair hΩ hb hg ρ cu cv i ξ θ := rfl

theorem canonicalLeadingForceCircleJet_contDiffAt {N:ℕ} {Ω:Set E}
    [CompactSpace (closure Ω)] (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) (ρ cu cv:ℝ) (i:Fin N)
    (ξ:Fin N→E) (θ:ℝ) (hξ:∀j,ξ j∈Ω)
    (hx:ξ i+(3*ρ) • circleNormal θ∈Ω)
    (hne:∀j,ξ i+(3*ρ) • circleNormal θ≠ξ j) :
    ContDiffAt ℝ 1 (fun z:(Fin N→E)×ℝ=>
      canonicalLeadingForceCircleJet hΩ hb hg ρ cu cv i z.1 z.2) (ξ,θ) := by
  have hs:ContDiffAt ℝ 1 (fun z:(Fin N→E)×ℝ=>
      canonicalGreenSum hΩ hb hg z.1 (z.1 i+(3*ρ) • circleNormal z.2)) (ξ,θ):=by
    apply ContDiffAt.sum
    intro j _
    exact (canonicalIndividualCirclePair_contDiffAt hΩ hb hg hholder hα₀ hα₀1 ρ i j ξ θ (hξ j) hx (hne j)).fst
  exact ((hs.const_smul cu).prodMk (hs.const_smul cv)).prodMk
    (canonicalCircleGradientPair_contDiffAt hΩ hb hg hholder hα₀ hα₀1 ρ cu cv i ξ θ hξ hx hne)

/-- Full scalar and spatial-gradient leading data, with actual ambient
configuration derivatives, at every angle and including boundary points of K. -/
theorem canonicalLeadingForceCircleJet_parameter_jets {N:ℕ} {Ω:Set E}
    [CompactSpace (closure Ω)] (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ρ:ℝ} (hρ:0<ρ)
    (cu cv:ℝ) {K:Set (Fin N→E)}
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) (i:Fin N) :
    let F:(Fin N→E)×ℝ→ForceCircleJet:=fun z=>canonicalLeadingForceCircleJet hΩ hb hg ρ cu cv i z.1 z.2
    (∀ξ∈K,∀θ:ℝ,ContDiffAt ℝ 1 F (ξ,θ)) ∧
      ContinuousOn (movingParameterDerivative F) (K×ˢ(univ:Set ℝ)) ∧
      ∀ξ∈K,∀θ:ℝ,HasFDerivAt (fun β=>F (β,θ)) (movingParameterDerivative F (ξ,θ)) ξ := by
  let F:(Fin N→E)×ℝ→ForceCircleJet:=fun z=>canonicalLeadingForceCircleJet hΩ hb hg ρ cu cv i z.1 z.2
  have hFat:∀ξ∈K,∀θ:ℝ,ContDiffAt ℝ 1 F (ξ,θ):=by
    intro ξ hξ θ
    have hpoint:ξ i+(3*ρ) • circleNormal θ∈ball (ξ i) (4*ρ):=by
      simp only [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        circleNormal_norm,mul_one,abs_of_pos (by positivity : 0<3*ρ)]
      linarith
    apply canonicalLeadingForceCircleJet_contDiffAt hΩ hb hg hholder hα₀ hα₀1 ρ cu cv i ξ θ
      (fun j=>hinside ξ hξ j (mem_ball_self (by positivity))) (hinside ξ hξ i hpoint)
    intro j
    by_cases hij:i=j
    · subst j
      intro he
      have hz:(3*ρ) • circleNormal θ=0:=add_left_cancel (he.trans (add_zero _).symm)
      have hn:=congrArg norm hz
      simp only [norm_smul,Real.norm_eq_abs,circleNormal_norm,mul_one,norm_zero,
        abs_of_pos (by positivity : 0<3*ρ)] at hn
      linarith
    · intro he
      exact Set.disjoint_left.mp (hsep ξ hξ i j hij) hpoint (he.symm ▸ mem_ball_self (by positivity))
  refine ⟨hFat,?_,?_⟩
  · rintro ⟨ξ,θ⟩ ⟨hξ,_⟩
    exact ((hFat ξ hξ θ).continuousAt_fderiv (by norm_num)).clm_comp
      continuousAt_const |>.continuousWithinAt
  · intro ξ hξ θ
    have hline:HasFDerivAt (fun β:Fin N→E=>(β,θ))
        (ContinuousLinearMap.inl ℝ (Fin N→E) ℝ) ξ:=by
      simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using
        ((ContinuousLinearMap.inl ℝ (Fin N→E) ℝ).hasFDerivAt (x:=ξ)).add_const ((0:Fin N→E),θ)
    exact ((hFat ξ hξ θ).differentiableAt (by norm_num)).hasFDerivAt.comp ξ hline

theorem canonicalLeadingForceCircleJet_derivative_snd {N:ℕ} {Ω:Set E}
    [CompactSpace (closure Ω)] (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ρ:ℝ} (hρ:0<ρ)
    (cu cv:ℝ) {K:Set (Fin N→E)}
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (i:Fin N) (ξ:Fin N→E) (hξ:ξ∈K) (θ:ℝ) :
    (ContinuousLinearMap.snd ℝ (ℝ×ℝ) (E×E)).comp
      (movingParameterDerivative (fun z:(Fin N→E)×ℝ=>
        canonicalLeadingForceCircleJet hΩ hb hg ρ cu cv i z.1 z.2) (ξ,θ))=
      movingParameterDerivative (fun z:(Fin N→E)×ℝ=>
        canonicalCircleGradientPair hΩ hb hg ρ cu cv i z.1 z.2) (ξ,θ) := by
  have hF:=(canonicalLeadingForceCircleJet_parameter_jets hΩ hb hg hholder hα₀ hα₀1 hρ cu cv hinside hsep i).2.2 ξ hξ θ
  have hA:=(canonicalCircleGradientPair_parameter_jets hΩ hb hg hholder hα₀ hα₀1 hρ cu cv hinside hsep i).2.2 ξ hξ θ
  exact ((ContinuousLinearMap.snd ℝ (ℝ×ℝ) (E×E)).hasFDerivAt.comp ξ hF).unique hA

end PlanarArxiv.Construction
