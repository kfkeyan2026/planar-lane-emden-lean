import ReducedCanonicalLeadingForceBoundsIntegrated
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedCanonicalLeadingForceJetIntegrated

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

def canonicalCircleScalar {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x) (ρ:ℝ) (i:Fin N)
    (z:(Fin N→E)×ℝ) : ℝ :=
  canonicalGreenSum hΩ hb hg z.1 (z.1 i+(3*ρ) • circleNormal z.2)

theorem canonicalCircleScalar_parameter_derivative {N:ℕ} {Ω:Set E}
    [CompactSpace (closure Ω)] (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ρ:ℝ} (hρ:0<ρ)
    {K:Set (Fin N→E)}
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (i:Fin N) (ξ:Fin N→E) (hξ:ξ∈K) (θ:ℝ) :
    let S:=canonicalCircleScalar hΩ hb hg ρ i
    HasFDerivAt (fun β=>S (β,θ)) (movingParameterDerivative S (ξ,θ)) ξ := by
  have hFat:ContDiffAt ℝ 1 (canonicalCircleScalar hΩ hb hg ρ i) (ξ,θ):=by
    have hs:=((canonicalLeadingForceCircleJet_parameter_jets hΩ hb hg hholder hα₀ hα₀1 hρ 1 0 hinside hsep i).1 ξ hξ θ).fst.fst
    change ContDiffAt ℝ 1 (fun z=>(1:ℝ)*canonicalCircleScalar hΩ hb hg ρ i z) (ξ,θ) at hs
    simpa only [one_mul] using hs
  have hline:HasFDerivAt (fun β:Fin N→E=>(β,θ))
      (ContinuousLinearMap.inl ℝ (Fin N→E) ℝ) ξ:=by
    simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using
      ((ContinuousLinearMap.inl ℝ (Fin N→E) ℝ).hasFDerivAt (x:=ξ)).add_const ((0:Fin N→E),θ)
  exact (hFat.differentiableAt (by norm_num)).hasFDerivAt.comp ξ hline

/-- The scalar values and their actual configuration derivatives have
their own uniform bound, before introducing either leading coefficient. -/
theorem canonicalCircleScalar_uniform_all_angles {N:ℕ} {Ω:Set E}
    [CompactSpace (closure Ω)] (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ρ:ℝ} (hρ:0<ρ)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃C:ℝ,0<C ∧ ∀i:Fin N,∀ξ∈K,∀θ:ℝ,
      let S:=canonicalCircleScalar hΩ hb hg ρ i
      |S (ξ,θ)|+‖movingParameterDerivative S (ξ,θ)‖≤C := by
  classical
  obtain ⟨C,hC,hbound⟩:=canonicalIndividualCirclePair_uniform_all_angles hΩ hb hg hholder hα₀ hα₀1 hρ hK hinside hsep
  refine ⟨(N+1)*C,by positivity,?_⟩
  intro i ξ hξ θ S
  let F:=fun j (z:(Fin N→E)×ℝ)=>canonicalIndividualCirclePair hΩ hb hg ρ i j z.1 z.2
  let D:=fun j=>movingParameterDerivative (F j) (ξ,θ)
  let Dj:=fun j=>(ContinuousLinearMap.fst ℝ ℝ E).comp (D j)
  have hpart j:HasFDerivAt (fun β=>(F j (β,θ)).1) (Dj j) ξ:=
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp ξ
      ((canonicalIndividualCirclePair_parameter_jets hΩ hb hg hholder hα₀ hα₀1 hρ hinside hsep i j).2.2 ξ hξ θ)
  have hsum:HasFDerivAt (fun β=>S (β,θ)) (∑j,Dj j) ξ:=by
    exact HasFDerivAt.fun_sum (u:=Finset.univ) (fun j _=>hpart j)
  have hde:movingParameterDerivative S (ξ,θ)=∑j,Dj j:=
    (canonicalCircleScalar_parameter_derivative hΩ hb hg hholder hα₀ hα₀1 hρ hinside hsep i ξ hξ θ).unique hsum
  have hb' j:|(F j (ξ,θ)).1|+‖Dj j‖≤C:=by
    have hh:=hbound i j ξ hξ θ
    change |(F j (ξ,θ)).1|+‖(F j (ξ,θ)).2‖+
      ‖Dj j‖+‖(ContinuousLinearMap.snd ℝ ℝ E).comp (D j)‖≤C at hh
    linarith [norm_nonneg (F j (ξ,θ)).2,norm_nonneg ((ContinuousLinearMap.snd ℝ ℝ E).comp (D j))]
  have hval:|S (ξ,θ)|≤∑j,|(F j (ξ,θ)).1|:=by
    simpa only [S,canonicalCircleScalar,canonicalGreenSum,F,canonicalIndividualCirclePair]
      using Finset.abs_sum_le_sum_abs (fun j:Fin N=>(F j (ξ,θ)).1) Finset.univ
  rw [hde]
  calc
    _ ≤ (∑j,|(F j (ξ,θ)).1|)+(∑j,‖Dj j‖) := add_le_add hval (norm_sum_le _ _)
    _ = ∑j, (|(F j (ξ,θ)).1|+‖Dj j‖) := (Finset.sum_add_distrib).symm
    _ ≤ ∑j:Fin N,C := Finset.sum_le_sum (fun j _=>hb' j)
    _ = (N:ℝ)*C := by simp
    _ ≤ (N+1)*C := by nlinarith

/-- Full scalar and gradient leading jets, including the whole actual
configuration derivative, uniformly for a bounded pair of coefficients. -/
theorem canonicalLeadingForceCircleJet_uniform_bounded_coefficients {N:ℕ} {Ω:Set E}
    [CompactSpace (closure Ω)] (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ρ:ℝ} (hρ:0<ρ)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {B:ℝ} (hB:0≤B) :
    ∃C:ℝ,0<C ∧ ∀cu cv:ℝ,|cu|+|cv|≤B → ∀i:Fin N,∀ξ∈K,∀θ:ℝ,
      let F:(Fin N→E)×ℝ→ForceCircleJet:=fun z=>canonicalLeadingForceCircleJet hΩ hb hg ρ cu cv i z.1 z.2
      ‖F (ξ,θ)‖+‖movingParameterDerivative F (ξ,θ)‖≤C := by
  obtain ⟨Cs,hCs,hscalar⟩:=canonicalCircleScalar_uniform_all_angles hΩ hb hg hholder hα₀ hα₀1 hρ hK hinside hsep
  obtain ⟨Cg,hCg,hgrad⟩:=canonicalCircleGradientPair_uniform_all_angles hΩ hb hg hholder hα₀ hα₀1 hρ hK hinside hsep hB
  refine ⟨1+B*Cs+Cg,by positivity,?_⟩
  intro cu cv hcc i ξ hξ θ F
  let S:=canonicalCircleScalar hΩ hb hg ρ i
  let DS:=movingParameterDerivative S (ξ,θ)
  let A:=fun z:(Fin N→E)×ℝ=>canonicalCircleGradientPair hΩ hb hg ρ cu cv i z.1 z.2
  let DA:=movingParameterDerivative A (ξ,θ)
  let DV:=((cu • DS).prod (cv • DS))
  have hs:HasFDerivAt (fun β=>S (β,θ)) DS ξ:=
    canonicalCircleScalar_parameter_derivative hΩ hb hg hholder hα₀ hα₀1 hρ hinside hsep i ξ hξ θ
  have ha:HasFDerivAt (fun β=>A (β,θ)) DA ξ:=
    (canonicalCircleGradientPair_parameter_jets hΩ hb hg hholder hα₀ hα₀1 hρ cu cv hinside hsep i).2.2 ξ hξ θ
  have hF:HasFDerivAt (fun β=>F (β,θ)) (DV.prod DA) ξ:=
    ((hs.const_smul cu).prodMk (hs.const_smul cv)).prodMk ha
  have hDF:movingParameterDerivative F (ξ,θ)=DV.prod DA:=
    ((canonicalLeadingForceCircleJet_parameter_jets hΩ hb hg hholder hα₀ hα₀1 hρ cu cv hinside hsep i).2.2 ξ hξ θ).unique hF
  have hcu:|cu|≤B:=(le_add_of_nonneg_right (abs_nonneg cv)).trans hcc
  have hcv:|cv|≤B:=(le_add_of_nonneg_left (abs_nonneg cu)).trans hcc
  have hv:‖F (ξ,θ)‖≤B*|S (ξ,θ)|+‖A (ξ,θ)‖:=by
    change max (max ‖cu*S (ξ,θ)‖ ‖cv*S (ξ,θ)‖) ‖A (ξ,θ)‖≤_
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul]
    apply max_le
    · exact (max_le (mul_le_mul_of_nonneg_right hcu (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hcv (abs_nonneg _))).trans (le_add_of_nonneg_right (norm_nonneg _))
    · exact le_add_of_nonneg_left (mul_nonneg hB (abs_nonneg _))
  have hd:‖movingParameterDerivative F (ξ,θ)‖≤B*‖DS‖+‖DA‖:=by
    rw [hDF,ContinuousLinearMap.opNorm_prod,Prod.norm_def]
    apply max_le
    · change ‖(cu • DS).prod (cv • DS)‖≤_
      rw [ContinuousLinearMap.opNorm_prod,Prod.norm_def,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact (max_le (mul_le_mul_of_nonneg_right hcu (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hcv (norm_nonneg _))).trans (le_add_of_nonneg_right (norm_nonneg _))
    · exact le_add_of_nonneg_left (mul_nonneg hB (norm_nonneg _))
  have hsbound:=mul_le_mul_of_nonneg_left (hscalar i ξ hξ θ) hB
  have habound:=hgrad cu cv hcc i ξ hξ θ
  change B*(|S (ξ,θ)|+‖DS‖)≤B*Cs at hsbound
  change ‖A (ξ,θ)‖+‖DA‖≤Cg at habound
  linarith

/-- The manuscript coefficients are uniformly controlled before kappa
is chosen; the complete leading circle jet and its derivative are bounded. -/
theorem canonicalLeadingForceCircleJet_uniform_kappa {N:ℕ} {Ω:Set E}
    [CompactSpace (closure Ω)] (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ρ k₀ k₁:ℝ}
    (hρ:0<ρ) (hk₀:0<k₀) (hk:k₀≤k₁)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃C:ℝ,0<C ∧ ∀κ∈Icc k₀ k₁,∀i:Fin N,∀ξ∈K,∀θ:ℝ,
      let F:(Fin N→E)×ℝ→ForceCircleJet:=fun z=>canonicalLeadingForceCircleJet hΩ hb hg ρ
        (canonicalOuterCoefficientU κ) (canonicalOuterCoefficientV κ) i z.1 z.2
      ‖F (ξ,θ)‖+‖movingParameterDerivative F (ξ,θ)‖≤C := by
  obtain ⟨B,_b,hB,_hb,hcoeff⟩:=canonical_outer_coefficients_uniform_bounds hk₀ hk
  obtain ⟨C,hC,hbound⟩:=canonicalLeadingForceCircleJet_uniform_bounded_coefficients hΩ hb hg hholder hα₀ hα₀1 hρ hK hinside hsep hB.le
  exact ⟨C,hC,fun κ hκ=>hbound _ _ (hcoeff κ hκ).1⟩

end PlanarArxiv.Construction
