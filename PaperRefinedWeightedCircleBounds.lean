import RefinedWeightedCircleBounds
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperRefinedActualWeightedCircleJet
import PaperRefinedActualCoefficientFirstJet
import RefinedWeightedFirstJet
import PaperReducedCanonicalCircleAllAnglesIntegrated

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching Matching.C1Algebra MatchingGreen ReducedC1
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The literal exact weighted circle field and its full configuration
linear derivative have a common bound before p, kappa and the centers.
Both coefficient jets and all individual Green jets are derived internally. -/
theorem uniform_actual_weighted_circle_first_jet {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hρ:0<ρ)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀j,ball (ξ j) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃P B:ℝ,1<P ∧ 0<B ∧ ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→∀hp:1<p,∀hq:1<κ*p,
    ∀z:(Fin N→E)→Fin N→ℝ×ℝ,∀ξ∈K,
    (∀ᶠβ in 𝓝 ξ,‖z β-leadingConfiguration κ (canonicalRobin hΩ hb hg)
      (fun x q=>canonicalGreen hΩ hb hg (x,q)) β‖≤1 ∧
      matchingSystem p κ (canonicalRobin hΩ hb hg)
        (fun x q=>canonicalGreen hΩ hb hg (x,q)) β (z β)=0)→
    ∀i:Fin N,∀θ:ℝ,
    let a:=fun β j=>exactOuterAlpha p κ (z β j).1 (z β j).2 hp hq
    let b:=fun β j=>exactOuterBeta p κ (z β j).1 (z β j).2 hp hq
    let L:=fun w:(Fin N→E)×ℝ=>weightedForceCircleJet hΩ hb hg ρ a b i w.1 w.2
    ContDiffAt ℝ 1 L (ξ,θ) ∧ ‖L (ξ,θ)‖+‖movingParameterDerivative L (ξ,θ)‖≤B := by
  classical
  let :CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨P₁,A,b,hP₁,hA,_hb,hreg⟩:=uniform_actual_exact_coefficient_regular_bounds
    hΩ hb hg hJ hk₀ hk hK hsub
  obtain ⟨P₂,D,_hP₂,hD,hder⟩:=uniform_actual_exact_coefficient_derivative
    hΩ hb hg hJ hk₀ hk hK hsub
  obtain ⟨M,hM,hgreen⟩:=canonicalIndividualCirclePair_uniform_all_angles
    hΩ hb hg hholder hα₀ hα₀1 hρ hK hinside hsep
  refine ⟨max P₁ P₂,6*(N:ℝ)*(A+D)*M+1,hP₁.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ hpP hκ hp hq z ξ hξ hnear i θ a b' L
  have hc:=hreg p κ ((le_max_left _ _).trans hpP) hκ hp hq z ξ hξ hnear
  have hd:=hder p κ ((le_max_right _ _).trans hpP) hκ hp hq z ξ hξ hnear
  have hDp:D/p≤D:=(div_le_iff₀ (zero_lt_one.trans hp)).mpr (by nlinarith)
  have ha j:BoundAt (fun y=>a y j) ξ (A+D):=by
    refine ⟨(hc j).1.differentiableAt (by norm_num),?_,?_⟩
    · have hh:|a ξ j|+|b' ξ j|≤A:=(hc j).2.2.2.2
      linarith [abs_nonneg (b' ξ j)]
    · have hh:‖fderiv ℝ (fun y=>a y j) ξ‖+‖fderiv ℝ (fun y=>b' y j) ξ‖≤D/p:=hd j
      linarith [norm_nonneg (fderiv ℝ (fun y=>b' y j) ξ)]
  have hb' j:BoundAt (fun y=>b' y j) ξ (A+D):=by
    refine ⟨(hc j).2.1.differentiableAt (by norm_num),?_,?_⟩
    · have hh:|a ξ j|+|b' ξ j|≤A:=(hc j).2.2.2.2
      linarith [abs_nonneg (a ξ j)]
    · have hh:‖fderiv ℝ (fun y=>a y j) ξ‖+‖fderiv ℝ (fun y=>b' y j) ξ‖≤D/p:=hd j
      linarith [norm_nonneg (fderiv ℝ (fun y=>a y j) ξ)]
  let G:=fun j (y:Fin N→E)=>canonicalIndividualCirclePair hΩ hb hg ρ i j y θ
  let DG:=fun j=>movingParameterDerivative
    (fun w:(Fin N→E)×ℝ=>canonicalIndividualCirclePair hΩ hb hg ρ i j w.1 w.2) (ξ,θ)
  have hGj j:HasFDerivAt (G j) (DG j) ξ:=
    (canonicalIndividualCirclePair_parameter_jets hΩ hb hg hholder hα₀ hα₀1 hρ hinside hsep i j).2.2 ξ hξ θ
  have hGv j:‖G j ξ‖≤M:=by
    have hh:=hgreen i j ξ hξ θ
    change |(G j ξ).1|+‖(G j ξ).2‖+
      ‖(ContinuousLinearMap.fst ℝ ℝ E).comp (DG j)‖+
      ‖(ContinuousLinearMap.snd ℝ ℝ E).comp (DG j)‖≤M at hh
    rw [Prod.norm_def,Real.norm_eq_abs]
    apply max_le <;> linarith [norm_nonneg (G j ξ).2,abs_nonneg (G j ξ).1,
      norm_nonneg ((ContinuousLinearMap.fst ℝ ℝ E).comp (DG j)),
      norm_nonneg ((ContinuousLinearMap.snd ℝ ℝ E).comp (DG j))]
  have hGd j:‖fderiv ℝ (G j) ξ‖≤M:=by
    rw [(hGj j).fderiv]
    have hh:=hgreen i j ξ hξ θ
    change |(G j ξ).1|+‖(G j ξ).2‖+
      ‖(ContinuousLinearMap.fst ℝ ℝ E).comp (DG j)‖+
      ‖(ContinuousLinearMap.snd ℝ ℝ E).comp (DG j)‖≤M at hh
    have hf:‖(ContinuousLinearMap.fst ℝ ℝ E).comp (DG j)‖≤M:=by
      linarith [abs_nonneg (G j ξ).1,norm_nonneg (G j ξ).2,
        norm_nonneg ((ContinuousLinearMap.snd ℝ ℝ E).comp (DG j))]
    have hs:‖(ContinuousLinearMap.snd ℝ ℝ E).comp (DG j)‖≤M:=by
      linarith [abs_nonneg (G j ξ).1,norm_nonneg (G j ξ).2,
        norm_nonneg ((ContinuousLinearMap.fst ℝ ℝ E).comp (DG j))]
    apply ContinuousLinearMap.opNorm_le_bound _ hM.le
    intro v
    rw [Prod.norm_def]
    apply max_le
    · exact (((ContinuousLinearMap.fst ℝ ℝ E).comp (DG j)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hf (norm_nonneg v))
    · exact (((ContinuousLinearMap.snd ℝ ℝ E).comp (DG j)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hs (norm_nonneg v))
  let U:=fun y=>∑j,a y j • G j y
  let V:=fun y=>∑j,b' y j • G j y
  have hu:=finite_smul_first_jet_bound Finset.univ (fun j y=>a y j) G ξ
    (fun j _=>ha j) (fun j _=>(hGj j).differentiableAt) (fun j _=>hGv j) (fun j _=>hGd j)
  have hv:=finite_smul_first_jet_bound Finset.univ (fun j y=>b' y j) G ξ
    (fun j _=>hb' j) (fun j _=>(hGj j).differentiableAt) (fun j _=>hGv j) (fun j _=>hGd j)
  have hLc:ContDiffAt ℝ 1 L (ξ,θ):=weightedForceCircleJet_contDiffAt_of_geometry
    hΩ hb hg hholder hα₀ hα₀1 hρ a b' ξ (fun j=>(hc j).1) (fun j=>(hc j).2.1)
      (hinside ξ hξ) (hsep ξ hξ) i θ
  let X:=fun y:Fin N→E=>y i+(3*ρ) • circleNormal θ
  have hpoint:X ξ∈ball (ξ i) (4*ρ):=by
    simp only [X,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      circleNormal_norm,mul_one,abs_of_pos (by positivity : 0<3*ρ)]
    linarith
  have hne j:X ξ≠ξ j:=by
    by_cases hij:i=j
    · subst j
      intro he
      have hn:=congrArg (fun y=>‖y-ξ i‖) he
      simp only [X,add_sub_cancel_left,sub_self,norm_zero,norm_smul,Real.norm_eq_abs,
        circleNormal_norm,mul_one,abs_of_pos (by positivity : 0<3*ρ)] at hn
      linarith
    · intro he
      exact Set.disjoint_left.mp (hsep ξ hξ i j hij) hpoint
        (he.symm ▸ mem_ball_self (by positivity))
  have hX:Continuous X:=(continuous_apply i).add continuous_const
  have hgeom:∀ᶠy in 𝓝 ξ,∀j,y j∈Ω ∧ X y∈Ω ∧ X y≠y j:=by
    apply Filter.eventually_all.mpr
    intro j
    exact ((continuous_apply j).continuousAt.eventually (hΩ.mem_nhds ((hsub hξ).1 j))).and
      ((hX.continuousAt.eventually (hΩ.mem_nhds (hinside ξ hξ i hpoint))).and
        ((hX.prodMk (continuous_apply j)).continuousAt.eventually
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (hne j))))
  have heq:(fun y=>L (y,θ)) =ᶠ[𝓝 ξ] (fun y=>forcePairRepack (U y,V y)):=by
    filter_upwards [hgeom] with y hy
    exact weightedForceCircleJet_eq_repack hΩ hb hg ρ a b' i y θ
      (fun j=>(hy j).1) (hy i).2.1 (fun j=>(hy j).2.2)
  have hline:HasFDerivAt (fun y:Fin N→E=>(y,θ)) (ContinuousLinearMap.inl ℝ (Fin N→E) ℝ) ξ:=by
    simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using
      ((ContinuousLinearMap.inl ℝ (Fin N→E) ℝ).hasFDerivAt (x:=ξ)).add_const ((0:Fin N→E),θ)
  have hderL:HasFDerivAt L (fderiv ℝ L (ξ,θ)) (ξ,θ):=
    (hLc.differentiableAt (by norm_num)).hasFDerivAt
  have hLF:HasFDerivAt (fun y=>L (y,θ)) (movingParameterDerivative L (ξ,θ)) ξ:=by
    exact hderL.comp ξ hline
  have hRF:=forcePairRepack.hasFDerivAt.comp ξ (hu.1.hasFDerivAt.prodMk hv.1.hasFDerivAt)
  have hDF:movingParameterDerivative L (ξ,θ)=
      forcePairRepack.comp ((fderiv ℝ U ξ).prod (fderiv ℝ V ξ)):=
    hLF.unique (hRF.congr_of_eventuallyEq heq)
  have hnormD:‖movingParameterDerivative L (ξ,θ)‖≤‖fderiv ℝ U ξ‖+‖fderiv ℝ V ξ‖:=by
    rw [hDF]
    apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    intro v
    change ‖forcePairRepack (fderiv ℝ U ξ v,fderiv ℝ V ξ v)‖≤_
    rw [forcePairRepack_norm]
    apply max_le
    · exact ((fderiv ℝ U ξ).le_opNorm v).trans (by gcongr; exact le_add_of_nonneg_right (norm_nonneg _))
    · exact ((fderiv ℝ V ξ).le_opNorm v).trans (by gcongr; exact le_add_of_nonneg_left (norm_nonneg _))
  refine ⟨hLc,?_⟩
  rw [heq.eq_of_nhds,forcePairRepack_norm]
  have hval:max ‖U ξ‖ ‖V ξ‖≤‖U ξ‖+‖V ξ‖:=max_le
    (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have huB:‖U ξ‖+‖fderiv ℝ U ξ‖≤3*(N:ℝ)*(A+D)*M:=by simpa using hu.2
  have hvB:‖V ξ‖+‖fderiv ℝ V ξ‖≤3*(N:ℝ)*(A+D)*M:=by simpa using hv.2
  linarith

end PlanarArxiv.Construction
