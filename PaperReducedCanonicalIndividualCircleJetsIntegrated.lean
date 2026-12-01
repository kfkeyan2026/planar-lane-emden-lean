import ReducedCanonicalIndividualCircleJetsIntegrated
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedCanonicalCircleGradientC1Integrated

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge ReducedC1
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The individual Green value and spatial gradient on a moving testing
circle. Both indices are retained before taking any finite sum. -/
def canonicalIndividualCirclePair {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x) (ρ:ℝ) (i j:Fin N)
    (ξ:Fin N→E) (θ:ℝ) : ℝ×E :=
  (canonicalGreen hΩ hb hg (ξ i+(3*ρ) • circleNormal θ,ξ j),
   DeGiorgi.smoothGradField (fun y=>canonicalGreen hΩ hb hg (y,ξ j))
     (ξ i+(3*ρ) • circleNormal θ))

theorem canonicalIndividualCirclePair_contDiffAt {N:ℕ} {Ω:Set E}
    [CompactSpace (closure Ω)] (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) (ρ:ℝ) (i j:Fin N)
    (ξ:Fin N→E) (θ:ℝ) (hq:ξ j∈Ω)
    (hx:ξ i+(3*ρ) • circleNormal θ∈Ω)
    (hne:ξ i+(3*ρ) • circleNormal θ≠ξ j) :
    ContDiffAt ℝ 1
      (fun z:(Fin N→E)×ℝ=>canonicalIndividualCirclePair hΩ hb hg ρ i j z.1 z.2) (ξ,θ) := by
  let J (z:(Fin N→E)×ℝ) : E×E := (z.1 j,z.1 i+(3*ρ) • circleNormal z.2)
  have hJ : ContDiff ℝ 1 J :=
    ((contDiff_apply ℝ E j).comp contDiff_fst).prodMk
      (((contDiff_apply ℝ E i).comp contDiff_fst).add
        ((circleNormal_contDiff.comp contDiff_snd).const_smul (3*ρ)))
  have hmem : J (ξ,θ)∈greenGradientDomain Ω := ⟨hq,hx,hne⟩
  have hgrad := ((canonicalGreen_smoothGradField_joint_contDiffOn_one hΩ hb hg hholder hα₀ hα₀1).contDiffAt
    ((greenGradientDomain_isOpen hΩ).mem_nhds hmem)).comp (ξ,θ) hJ.contDiffAt
  have hopen : IsOpen {w:E×E|w.1∈Ω ∧ w.2∈Ω ∧ w.1≠w.2} :=
    (hΩ.preimage continuous_fst).inter ((hΩ.preimage continuous_snd).inter
      (isOpen_ne_fun continuous_fst continuous_snd))
  have hs := (canonicalGreen_contDiffOn_one hΩ hb hg).contDiffAt
    (hopen.mem_nhds (show (ξ i+(3*ρ) • circleNormal θ,ξ j)∈_ from ⟨hx,hq,hne⟩))
  have hvalue := hs.comp (ξ,θ) (hJ.contDiffAt.snd.prodMk hJ.contDiffAt.fst)
  exact hvalue.prodMk hgrad

/-- Actual configuration derivatives of each individual kernel, with joint
continuity including the moving angle. The compact configuration set need
not have interior. -/
theorem canonicalIndividualCirclePair_parameter_jets {N:ℕ} {Ω:Set E}
    [CompactSpace (closure Ω)] (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ρ:ℝ} (hρ:0<ρ)
    {K:Set (Fin N→E)}
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (i j:Fin N) :
    let F:(Fin N→E)×ℝ→ℝ×E := fun z=>canonicalIndividualCirclePair hΩ hb hg ρ i j z.1 z.2
    ContDiffOn ℝ 1 F (K×ˢ(univ:Set ℝ)) ∧
      ContinuousOn (movingParameterDerivative F) (K×ˢ(univ:Set ℝ)) ∧
      ∀ξ∈K,∀θ:ℝ,HasFDerivAt (fun β=>F (β,θ)) (movingParameterDerivative F (ξ,θ)) ξ := by
  let F:(Fin N→E)×ℝ→ℝ×E := fun z=>canonicalIndividualCirclePair hΩ hb hg ρ i j z.1 z.2
  have hFat : ∀z∈K×ˢ(univ:Set ℝ),ContDiffAt ℝ 1 F z := by
    rintro ⟨ξ,θ⟩ ⟨hξ,_⟩
    have hpoint : ξ i+(3*ρ) • circleNormal θ ∈ ball (ξ i) (4*ρ) := by
      simp only [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        circleNormal_norm,mul_one,abs_of_pos (by positivity : 0<3*ρ)]
      linarith
    apply canonicalIndividualCirclePair_contDiffAt hΩ hb hg hholder hα₀ hα₀1 ρ i j ξ θ
      (hinside ξ hξ j (mem_ball_self (by positivity))) (hinside ξ hξ i hpoint)
    by_cases hij:i=j
    · subst j
      intro he
      have hz:(3*ρ) • circleNormal θ=0 := add_left_cancel (he.trans (add_zero _).symm)
      have hn := congrArg norm hz
      simp only [norm_smul,Real.norm_eq_abs,circleNormal_norm,mul_one,norm_zero,
        abs_of_pos (by positivity : 0<3*ρ)] at hn
      linarith
    · intro he
      exact Set.disjoint_left.mp (hsep ξ hξ i j hij) hpoint
        (he.symm ▸ mem_ball_self (by positivity))
  refine ⟨fun z hz=>(hFat z hz).contDiffWithinAt,?_,?_⟩
  · intro z hz
    exact ((hFat z hz).continuousAt_fderiv (by norm_num)).clm_comp
      continuousAt_const |>.continuousWithinAt
  · intro ξ hξ θ
    have hline : HasFDerivAt (fun β:Fin N→E=>(β,θ))
        (ContinuousLinearMap.inl ℝ (Fin N→E) ℝ) ξ := by
      simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using
        ((ContinuousLinearMap.inl ℝ (Fin N→E) ℝ).hasFDerivAt (x:=ξ)).add_const ((0:Fin N→E),θ)
    exact ((hFat (ξ,θ) ⟨hξ,mem_univ _⟩).differentiableAt (by norm_num)).hasFDerivAt.comp ξ hline

/-- Uniform bounds for every individual scalar kernel, spatial gradient,
configuration derivative and mixed configuration/spatial derivative. -/
theorem canonicalIndividualCirclePair_uniform_jets {N:ℕ} {Ω:Set E}
    [CompactSpace (closure Ω)] (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ρ:ℝ} (hρ:0<ρ)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃C:ℝ,0<C ∧ ∀i j:Fin N,∀ξ∈K,∀θ∈Icc (-Real.pi) Real.pi,
      let F:(Fin N→E)×ℝ→ℝ×E := fun z=>canonicalIndividualCirclePair hΩ hb hg ρ i j z.1 z.2
      let D := movingParameterDerivative F (ξ,θ)
      |(F (ξ,θ)).1|+‖(F (ξ,θ)).2‖+
        ‖(ContinuousLinearMap.fst ℝ ℝ E).comp D‖+
        ‖(ContinuousLinearMap.snd ℝ ℝ E).comp D‖ ≤ C := by
  classical
  have hi (ij:Fin N×Fin N) : ∃C:ℝ,0<C ∧ ∀ξ∈K,∀θ∈Icc (-Real.pi) Real.pi,
      let F:(Fin N→E)×ℝ→ℝ×E := fun z=>canonicalIndividualCirclePair hΩ hb hg ρ ij.1 ij.2 z.1 z.2
      let D := movingParameterDerivative F (ξ,θ)
      |(F (ξ,θ)).1|+‖(F (ξ,θ)).2‖+
        ‖(ContinuousLinearMap.fst ℝ ℝ E).comp D‖+
        ‖(ContinuousLinearMap.snd ℝ ℝ E).comp D‖ ≤ C := by
    obtain ⟨hF,hD,_⟩ := canonicalIndividualCirclePair_parameter_jets hΩ hb hg hholder hα₀ hα₀1 hρ hinside hsep ij.1 ij.2
    have hDf : ContinuousOn (fun z:(Fin N→E)×ℝ =>
        (ContinuousLinearMap.fst ℝ ℝ E).comp (movingParameterDerivative
          (fun z:(Fin N→E)×ℝ=>canonicalIndividualCirclePair hΩ hb hg ρ ij.1 ij.2 z.1 z.2) z))
        (K×ˢ(univ:Set ℝ)) := continuousOn_const.clm_comp hD
    have hDs : ContinuousOn (fun z:(Fin N→E)×ℝ =>
        (ContinuousLinearMap.snd ℝ ℝ E).comp (movingParameterDerivative
          (fun z:(Fin N→E)×ℝ=>canonicalIndividualCirclePair hΩ hb hg ρ ij.1 ij.2 z.1 z.2) z))
        (K×ˢ(univ:Set ℝ)) := continuousOn_const.clm_comp hD
    have hN := ((hF.continuousOn.fst.abs.add hF.continuousOn.snd.norm).add
      hDf.norm).add hDs.norm
    have hsub : K×ˢIcc (-Real.pi) Real.pi ⊆ K×ˢ(univ:Set ℝ) := fun _ h=>⟨h.1,mem_univ _⟩
    obtain ⟨B,hB⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
      (hN.mono hsub)
    refine ⟨1+|B|,by positivity,?_⟩
    intro ξ hξ θ hθ
    have hh := hB (ξ,θ) ⟨hξ,hθ⟩
    dsimp only at hh ⊢
    simp only [Pi.add_apply,Real.norm_eq_abs] at hh
    rw [abs_of_nonneg (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _))
      (norm_nonneg _)) (norm_nonneg _))] at hh
    exact hh.trans (by linarith [le_abs_self B])
  choose C hC hBound using hi
  refine ⟨1+∑ij,C ij,add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun ij _=>(hC ij).le)),?_⟩
  intro i j ξ hξ θ hθ
  have hs : C (i,j)≤∑ij,C ij := Finset.single_le_sum (fun ij _=>(hC ij).le) (Finset.mem_univ (i,j))
  exact (hBound (i,j) ξ hξ θ hθ).trans (by linarith)

end PlanarArxiv.Construction
