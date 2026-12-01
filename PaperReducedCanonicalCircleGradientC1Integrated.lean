import ReducedCanonicalCircleGradientC1Integrated
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedCanonicalGreenJointGradientIntegrated
import ReducedMovingGradientC1
import PaperReducedC1CanonicalStressDerivative

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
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

private theorem smoothGradField_const_sum_eq {N:ℕ} (G:Fin N→E→ℝ) (c:ℝ) (x:E)
    (hG:∀j,DifferentiableAt ℝ (G j) x) :
    DeGiorgi.smoothGradField (fun y=>c*∑j,G j y) x =
      c • ∑j,DeGiorgi.smoothGradField (G j) x := by
  simp only [smoothGradField_eq_gradient,gradient]
  rw [fderiv_const_mul ((DifferentiableAt.fun_sum (fun j _=>hG j))) c,
    fderiv_fun_sum (fun j _=>hG j),map_smul,map_sum]

theorem canonicalCircleGradientPair_contDiffAt {N:ℕ} {Ω:Set E} [CompactSpace (closure Ω)]
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) (ρ cu cv:ℝ) (i:Fin N)
    (ξ:Fin N→E) (θ:ℝ) (hξ:∀j,ξ j∈Ω)
    (hx:ξ i+(3*ρ) • circleNormal θ∈Ω)
    (hne:∀j,ξ i+(3*ρ) • circleNormal θ≠ξ j) :
    ContDiffAt ℝ 1
      (fun z:(Fin N→E)×ℝ=>canonicalCircleGradientPair hΩ hb hg ρ cu cv i z.1 z.2) (ξ,θ) := by
  let J (j:Fin N) (z:(Fin N→E)×ℝ) : E×E :=
    (z.1 j,z.1 i+(3*ρ) • circleNormal z.2)
  have hJ (j:Fin N) : ContDiff ℝ 1 (J j) :=
    ((contDiff_apply ℝ E j).comp contDiff_fst).prodMk
      (((contDiff_apply ℝ E i).comp contDiff_fst).add
        ((circleNormal_contDiff.comp contDiff_snd).const_smul (3*ρ)))
  have hmem (j:Fin N) : J j (ξ,θ)∈greenGradientDomain Ω := ⟨hξ j,hx,hne j⟩
  let A (z:(Fin N→E)×ℝ) : E := ∑j,DeGiorgi.smoothGradField
    (fun y=>canonicalGreen hΩ hb hg (y,z.1 j)) (z.1 i+(3*ρ) • circleNormal z.2)
  have hA : ContDiffAt ℝ 1 A (ξ,θ) := by
    apply ContDiffAt.sum
    intro j _
    exact ((canonicalGreen_smoothGradField_joint_contDiffOn_one hΩ hb hg hholder hα₀ hα₀1).contDiffAt
      ((greenGradientDomain_isOpen hΩ).mem_nhds (hmem j))).comp (ξ,θ) (hJ j).contDiffAt
  have hn : ∀ᶠ z:(Fin N→E)×ℝ in 𝓝 (ξ,θ),∀j,J j z∈greenGradientDomain Ω :=
    Filter.eventually_all.mpr (fun j => (hJ j).continuous.continuousAt.tendsto.eventually
      ((greenGradientDomain_isOpen hΩ).mem_nhds (hmem j)))
  apply ((hA.const_smul cu).prodMk (hA.const_smul cv)).congr_of_eventuallyEq
  filter_upwards [hn] with z hz
  have hd (j:Fin N) : DifferentiableAt ℝ
      (fun y=>canonicalGreen hΩ hb hg (y,z.1 j)) (z.1 i+(3*ρ) • circleNormal z.2) := by
    have hp := hz j
    have hopen : IsOpen {w:E×E|w.1∈Ω ∧ w.2∈Ω ∧ w.1≠w.2} :=
      (hΩ.preimage continuous_fst).inter ((hΩ.preimage continuous_snd).inter
        (isOpen_ne_fun continuous_fst continuous_snd))
    have hc := (canonicalGreen_contDiffOn_one hΩ hb hg).contDiffAt
      (hopen.mem_nhds (show (z.1 i+(3*ρ) • circleNormal z.2,z.1 j)∈_
        from ⟨hp.2.1,hp.1,hp.2.2⟩))
    have ht : ContDiffAt ℝ 1 (fun y:E=>(y,z.1 j))
        (z.1 i+(3*ρ) • circleNormal z.2) := contDiffAt_id.prodMk contDiffAt_const
    exact (hc.comp (z.1 i+(3*ρ) • circleNormal z.2) ht).differentiableAt (by norm_num)
  unfold canonicalCircleGradientPair canonicalGreenSum
  rw [smoothGradField_const_sum_eq _ cu _ hd,smoothGradField_const_sum_eq _ cv _ hd]

theorem canonicalCircleGradientPair_parameter_jets {N:ℕ} {Ω:Set E} [CompactSpace (closure Ω)]
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ρ:ℝ} (hρ:0<ρ)
    (cu cv:ℝ) {K:Set (Fin N→E)}
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) (i:Fin N) :
    let F:(Fin N→E)×ℝ→E×E := fun z=>canonicalCircleGradientPair hΩ hb hg ρ cu cv i z.1 z.2
    ContDiffOn ℝ 1 F (K×ˢ (univ:Set ℝ)) ∧
      ContinuousOn (movingParameterDerivative F) (K×ˢ (univ:Set ℝ)) ∧
      ∀ξ∈K,∀θ:ℝ,HasFDerivAt (fun β=>F (β,θ)) (movingParameterDerivative F (ξ,θ)) ξ := by
  let F:(Fin N→E)×ℝ→E×E := fun z=>canonicalCircleGradientPair hΩ hb hg ρ cu cv i z.1 z.2
  have hFat : ∀z∈K×ˢ(univ:Set ℝ),ContDiffAt ℝ 1 F z := by
    rintro ⟨ξ,θ⟩ ⟨hξ,_⟩
    have hpoint : ξ i+(3*ρ) • circleNormal θ ∈ ball (ξ i) (4*ρ) := by
      simp only [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        circleNormal_norm,mul_one,abs_of_pos (by positivity : 0<3*ρ)]
      linarith
    apply canonicalCircleGradientPair_contDiffAt hΩ hb hg hholder hα₀ hα₀1 ρ cu cv i ξ θ
      (fun j=>hinside ξ hξ j (mem_ball_self (by positivity))) (hinside ξ hξ i hpoint)
    intro j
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

theorem canonicalCircleGradientPair_uniform_jets {N:ℕ} {Ω:Set E} [CompactSpace (closure Ω)]
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ρ:ℝ} (hρ:0<ρ)
    (cu cv:ℝ) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃C:ℝ,0<C ∧ ∀i:Fin N,∀ξ∈K,∀θ∈Icc (-Real.pi) Real.pi,
      ‖canonicalCircleGradientPair hΩ hb hg ρ cu cv i ξ θ‖+
        ‖movingParameterDerivative
          (fun z:(Fin N→E)×ℝ=>canonicalCircleGradientPair hΩ hb hg ρ cu cv i z.1 z.2)
          (ξ,θ)‖ ≤ C := by
  classical
  have hi (i:Fin N) : ∃C:ℝ,0<C ∧ ∀ξ∈K,∀θ∈Icc (-Real.pi) Real.pi,
      ‖canonicalCircleGradientPair hΩ hb hg ρ cu cv i ξ θ‖+
        ‖movingParameterDerivative
          (fun z:(Fin N→E)×ℝ=>canonicalCircleGradientPair hΩ hb hg ρ cu cv i z.1 z.2)
          (ξ,θ)‖ ≤ C := by
    obtain ⟨hA,hDA,_⟩ := canonicalCircleGradientPair_parameter_jets hΩ hb hg hholder hα₀ hα₀1 hρ cu cv
      hinside hsep i
    have hsub : K×ˢIcc (-Real.pi) Real.pi ⊆ K×ˢ(univ:Set ℝ) :=
      fun _ h=>⟨h.1,mem_univ _⟩
    obtain ⟨B,hB⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
      ((hA.continuousOn.norm.add hDA.norm).mono hsub)
    refine ⟨1+|B|,by positivity,?_⟩
    intro ξ hξ θ hθ
    have hh := hB (ξ,θ) ⟨hξ,hθ⟩
    simp only [Pi.add_apply,Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hh
    exact hh.trans (by linarith [le_abs_self B])
  choose C hC hBound using hi
  refine ⟨1+∑i,C i,add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun j _=>(hC j).le)),?_⟩
  intro i ξ hξ θ hθ
  have hs : C i≤∑j,C j := Finset.single_le_sum (fun j _=>(hC j).le) (Finset.mem_univ i)
  exact (hBound i ξ hξ θ hθ).trans (by linarith)

/-- The interaction gradient C1 conclusion is now independent of all
circle-jet hypotheses: the jets come from the actual canonical Green map. -/
theorem canonical_interaction_gradient_contDiffOn_one {N:ℕ} {Ω:Set E}
    [CompactSpace (closure Ω)]
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ρ:ℝ} (hρ:0<ρ)
    {U:Set (Fin N→E)} (hU:IsOpen U)
    (hinside:∀ξ∈U,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈U,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (i:Fin N) :
    ContDiffOn ℝ 1 (fun ξ=>canonicalInteractionGradient hΩ hb hg ξ i) U := by
  let DA := fun ξ θ=>movingParameterDerivative
    (fun z:(Fin N→E)×ℝ=>canonicalCircleGradientPair hΩ hb hg ρ 1 1 i z.1 z.2) (ξ,θ)
  obtain ⟨hA,hDA,hd⟩ := canonicalCircleGradientPair_parameter_jets hΩ hb hg hholder hα₀ hα₀1 hρ 1 1
    hinside hsep i
  exact (canonical_interaction_gradient_C1_from_circle_jets hΩ hb hg hρ
    (by norm_num : (1:ℝ)*1≠0) hU hinside hsep i DA
    (hA.continuousOn.mono (fun _ h=>⟨h.1,mem_univ _⟩))
    (hDA.mono (fun _ h=>⟨h.1,mem_univ _⟩)) (fun ξ hξ θ _=>hd ξ hξ θ)).1

end PlanarArxiv.Construction
