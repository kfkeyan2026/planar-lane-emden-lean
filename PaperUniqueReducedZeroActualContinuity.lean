import UniqueReducedZeroActualContinuity
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperNonlinearActualCorrection
import PaperNonlinearSameBranchBackground
import PaperSameBranchWeightContinuity
import PaperDirichletC1Stability
import ReducedJointC1
import ReducedForceContinuity
import ReducedCanonicalOuterCoefficientContinuity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Joint parameter continuity of the actual corrected closed C1 representatives,
derived from their nonlinear Dirichlet equations. The input family is retained;
no solution, matching branch or multiplier is reselected. -/
theorem chosen_actual_correction_closed_C1_continuous {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg m l u η Ccorr : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hH : 0 ≤ H) {K : Set (Fin N → E)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations N Ω) {χ : ℝ → ℝ} (hχ : Continuous χ) :
    ∃P:ℝ,0<P ∧ ∀p:ℝ,P≤p →
      ∀d:(Icc k₀ k₁ × K)→ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cg m K,
      (∀t,(d t).p=p) → (∀t,(d t).κ=t.1) → (∀t,(d t).ξ=t.2) →
      (∀t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2‖≤1) →
      ∀z:(Icc k₀ k₁ × K)→(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      ∀c:(Icc k₀ k₁ × K)→(Fin N×Fin 2→ℝ),Continuous z → Continuous c →
      ∀a:∀t,ActualNonlinearCorrection (d t) χ η Ccorr,
      (∀t,(a t).φ=closedDatumExtension (z t).1 ∧
        (a t).ψ=closedDatumExtension (z t).2 ∧ (a t).c=c t) →
      let U:=fun t x=>(d t).sumU x+(a t).φ x
      let V:=fun t x=>(d t).sumV x+(a t).ψ x
      (∀t,ContDiffOn ℝ 1 (U t) (closure Ω) ∧ ContDiffOn ℝ 1 (V t) (closure Ω)) ∧
      ∀t₀:Icc k₀ k₁ × K,∀ε>0,∀ᶠt in 𝓝 t₀,∀x∈closure Ω,
        |U t x-U t₀ x|+
        ‖fderivWithin ℝ (U t) (closure Ω) x-fderivWithin ℝ (U t₀) (closure Ω) x‖+
        (|V t x-V t₀ x|+
        ‖fderivWithin ℝ (V t) (closure Ω) x-fderivWithin ℝ (V t₀) (closure Ω) x‖)<ε := by
  classical
  let : CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  obtain ⟨P₀,hP₀,hBack⟩:=actual_same_branch_background_continuous
    (ρ:=ρ) (Cg:=Cg) (Cr:=Cg) hΩ hb hgraph hJ hk₀ hk hH hK hsub
  obtain ⟨P₁,hP₁,hWeights⟩:=actual_same_branch_weights_continuous hΩ hb hgraph hJ hk₀ hk hK hsub hχ
  refine ⟨P₀+P₁,by positivity,?_⟩
  intro p hp d hdp hdk hdx htube z c hzc hcc a ha
  dsimp only
  let T:=Icc k₀ k₁ × K
  obtain ⟨hBU,hBV,_hBR⟩:=hBack p (by linarith) d hdp hdk hdx htube
  have hmatch (t:T):matchingSystem p t.1 (canonicalRobin hΩ hb hgraph)
      (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2 (d t).z=0:=by
    simpa only [hdp,hdk,hdx] using (d t).hmatch
  obtain ⟨Q,hQc,hQe⟩:=hWeights p (by linarith) (fun t=>(d t).z) hmatch htube
  have hQeq (t:T) (j:Fin N×Fin 2) (x:closure Ω):Q t j x=(d t).testingWeight χ j x:=by
    simpa only [ActualLinearBackground.testingWeight,hdp,hdk,hdx] using hQe t j x
  let U:=fun t:T=>(d t).closedU+(z t).1
  let V:=fun t:T=>(d t).closedV+(z t).2
  have hUc:Continuous U:=hBU.add hzc.fst
  have hVc:Continuous V:=hBV.add hzc.snd
  have hUe (t:T) (x:closure Ω):U t x=(fun t x => (d t).sumU x+(a t).φ x) t x:=by
    change (d t).sumU x+(z t).1 x=(d t).sumU x+(a t).φ x
    rw [(ha t).1,closedDatumExtension_apply _ x x.property]
  have hVe (t:T) (x:closure Ω):V t x=(fun t x => (d t).sumV x+(a t).ψ x) t x:=by
    change (d t).sumV x+(z t).2 x=(d t).sumV x+(a t).ψ x
    rw [(ha t).2.1,closedDatumExtension_apply _ x x.property]
  have hpp (t:T):0 < p:=by rw [←hdp t]; linarith [(d t).hp]
  have hpq (t:T):0 < (t.1:ℝ)*p:=by rw [←hdp t,←hdk t]; linarith [(d t).hq]
  let FU:=fun t:T=>BoundedContinuousFunction.mkOfCompact
    (⟨fun x:closure Ω=>(max (V t x) 0)^p,
      ((V t).continuous.max continuous_const).rpow_const (fun _=>Or.inr (hpp t).le)⟩:C(closure Ω,ℝ))+
      finiteClosedSource (Q t) (c t)
  let FV:=fun t:T=>BoundedContinuousFunction.mkOfCompact
    (⟨fun x:closure Ω=>(max (U t x) 0)^((t.1:ℝ)*p),
      ((U t).continuous.max continuous_const).rpow_const (fun _=>Or.inr (hpq t).le)⟩:C(closure Ω,ℝ))+
      finiteClosedSource (Q t) (c t)
  have hQsource:Continuous (fun t:T=>finiteClosedSource (Q t) (c t)):=by
    rw [continuous_iff_continuousAt]
    intro t
    exact (finiteClosedSource_continuousAt (fun j=>(hQc j).continuousAt)).clm_apply hcc.continuousAt
  have hFU:Continuous FU:=by
    apply Continuous.add _ hQsource
    apply closed_family_continuous
    change Continuous (fun z:T×closure Ω=>(max (V z.1 z.2) 0)^p)
    exact (((hVc.comp continuous_fst).eval continuous_snd).max continuous_const).rpow_const
      (fun z=>Or.inr (hpp z.1).le)
  have hFV:Continuous FV:=by
    apply Continuous.add _ hQsource
    apply closed_family_continuous
    change Continuous (fun z:T×closure Ω=>(max (U z.1 z.2) 0)^((z.1.1:ℝ)*p))
    exact (((hUc.comp continuous_fst).eval continuous_snd).max continuous_const).rpow
      (((continuous_subtype_val.comp continuous_fst).comp continuous_fst).mul continuous_const)
      (fun z=>Or.inr (hpq z.1))
  have hPU (t:T):IsH01Poisson Ω (closedDatumExtension (FU t)) ((fun t x => (d t).sumU x+(a t).φ x) t):=by
    apply isH01Poisson_source_congr hΩ (a t).poissonU
    intro x hx
    simp only [closedDatumExtension_apply _ x (subset_closure hx),FU,
      BoundedContinuousFunction.add_apply,BoundedContinuousFunction.mkOfCompact_apply,ContinuousMap.coe_mk,
      finiteClosedSource_apply,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,smul_eq_mul]
    rw [hVe t ⟨x,subset_closure hx⟩]
    simp only [hQeq,hdp,(ha t).2.2]
  have hPV (t:T):IsH01Poisson Ω (closedDatumExtension (FV t)) ((fun t x => (d t).sumV x+(a t).ψ x) t):=by
    apply isH01Poisson_source_congr hΩ (a t).poissonV
    intro x hx
    simp only [closedDatumExtension_apply _ x (subset_closure hx),FV,
      BoundedContinuousFunction.add_apply,BoundedContinuousFunction.mkOfCompact_apply,ContinuousMap.coe_mk,
      finiteClosedSource_apply,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,smul_eq_mul]
    rw [hUe t ⟨x,subset_closure hx⟩]
    simp only [hQeq,hdp,hdk,(ha t).2.2]
  have hu (t:T):ContDiffOn ℝ 1 ((fun t x => (d t).sumU x+(a t).φ x) t) (closure Ω):=(a t).correctedU_C1
  have hv (t:T):ContDiffOn ℝ 1 ((fun t x => (d t).sumV x+(a t).ψ x) t) (closure Ω):=(a t).correctedV_C1
  refine ⟨fun t=>⟨hu t,hv t⟩,?_⟩
  intro t₀ ε hε
  have h1:=(closed_dirichlet_family_C1_continuousAt hΩ hb hgraph FU (fun t x => (d t).sumU x+(a t).φ x) hPU
    (fun t=>(hu t).continuousOn) (t₀:=t₀) hFU.continuousAt).2 (ε/2) (half_pos hε)
  have h2:=(closed_dirichlet_family_C1_continuousAt hΩ hb hgraph FV (fun t x => (d t).sumV x+(a t).ψ x) hPV
    (fun t=>(hv t).continuousOn) (t₀:=t₀) hFV.continuousAt).2 (ε/2) (half_pos hε)
  filter_upwards [h1,h2] with t ht ht'
  intro x hx
  linarith [ht x hx,ht' x hx]

/-- The literal force of any given canonical actual correction family is jointly
continuous in kappa and centers. All gradient continuity under the moving-circle
integral comes from the actual PDE. No target force continuity is an input. -/
theorem chosen_actual_force_joint_continuous {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg m l u η Ccorr : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hH : 0 ≤ H) {K : Set (Fin N → E)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations N Ω) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hρ : 0 < ρ) (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω) :
    ∃P:ℝ,0<P ∧ ∀p:ℝ,P≤p →
      ∀d:(Icc k₀ k₁ × K)→ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cg m K,
      (∀t,(d t).p=p) → (∀t,(d t).κ=t.1) → (∀t,(d t).ξ=t.2) →
      (∀t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2‖≤1) →
      ∀z:(Icc k₀ k₁ × K)→(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      ∀c:(Icc k₀ k₁ × K)→(Fin N×Fin 2→ℝ),Continuous z → Continuous c →
      ∀a:∀t,ActualNonlinearCorrection (d t) χ η Ccorr,
      (∀t,(a t).φ=closedDatumExtension (z t).1 ∧
        (a t).ψ=closedDatumExtension (z t).2 ∧ (a t).c=c t) →
      let F:=fun t:Icc k₀ k₁ × K=>fun i:Fin N=>
        nonlinearForce p ((t.1:ℝ)*p)
          (fun x=>(d t).sumU x+(a t).φ x) (fun x=>(d t).sumV x+(a t).ψ x)
          ((t.2:Fin N→E) i) (3*ρ)
      Continuous F ∧ Continuous (fun t=>
        (p^2/(canonicalOuterCoefficientU t.1*canonicalOuterCoefficientV t.1)) • F t) := by
  obtain ⟨P,hP,hC1⟩:=chosen_actual_correction_closed_C1_continuous
    (ρ:=ρ) (Cg:=Cg) (η:=η) (Ccorr:=Ccorr)
    hΩ hb hgraph hJ hk₀ hk hH hK hsub hχ
  refine ⟨P,hP,?_⟩
  intro p hp d hdp hdk hdx htube z c hzc hcc a ha
  dsimp only
  let force := fun t : Icc k₀ k₁ × K => fun i : Fin N => nonlinearForce p ((t.1:ℝ)*p)
    (fun x=>(d t).sumU x+(a t).φ x) (fun x=>(d t).sumV x+(a t).ψ x) ((t.2:Fin N→E) i) (3*ρ)
  let T:=Icc k₀ k₁ × K
  obtain ⟨hUV,hparam⟩:=hC1 p hp d hdp hdk hdx htube z c hzc hcc a ha
  have hparamU:∀t₀:T,∀ε>0,∀ᶠt in 𝓝 t₀,∀x∈closure Ω,
      |(fun t x => (d t).sumU x+(a t).φ x) t x-(fun t x => (d t).sumU x+(a t).φ x) t₀ x|+
      ‖fderivWithin ℝ ((fun t x => (d t).sumU x+(a t).φ x) t) (closure Ω) x-fderivWithin ℝ ((fun t x => (d t).sumU x+(a t).φ x) t₀) (closure Ω) x‖<ε:=by
    intro t₀ ε hε
    filter_upwards [hparam t₀ ε hε] with t ht
    intro x hx
    have hh:=ht x hx
    linarith [abs_nonneg ((fun t x => (d t).sumV x+(a t).ψ x) t x-(fun t x => (d t).sumV x+(a t).ψ x) t₀ x),
      norm_nonneg (fderivWithin ℝ ((fun t x => (d t).sumV x+(a t).ψ x) t) (closure Ω) x-fderivWithin ℝ ((fun t x => (d t).sumV x+(a t).ψ x) t₀) (closure Ω) x)]
  have hparamV:∀t₀:T,∀ε>0,∀ᶠt in 𝓝 t₀,∀x∈closure Ω,
      |(fun t x => (d t).sumV x+(a t).ψ x) t x-(fun t x => (d t).sumV x+(a t).ψ x) t₀ x|+
      ‖fderivWithin ℝ ((fun t x => (d t).sumV x+(a t).ψ x) t) (closure Ω) x-fderivWithin ℝ ((fun t x => (d t).sumV x+(a t).ψ x) t₀) (closure Ω) x‖<ε:=by
    intro t₀ ε hε
    filter_upwards [hparam t₀ ε hε] with t ht
    intro x hx
    have hh:=ht x hx
    linarith [abs_nonneg ((fun t x => (d t).sumU x+(a t).φ x) t x-(fun t x => (d t).sumU x+(a t).φ x) t₀ x),
      norm_nonneg (fderivWithin ℝ ((fun t x => (d t).sumU x+(a t).φ x) t) (closure Ω) x-fderivWithin ℝ ((fun t x => (d t).sumU x+(a t).φ x) t₀) (closure Ω) x)]
  obtain ⟨hU,_hDU,hGU⟩:=joint_value_fderiv_of_uniform_closed_C1 hΩ (fun t x => (d t).sumU x+(a t).φ x)
    (fun t=>(hUV t).1) hparamU
  obtain ⟨hV,_hDV,hGV⟩:=joint_value_fderiv_of_uniform_closed_C1 hΩ (fun t x => (d t).sumV x+(a t).ψ x)
    (fun t=>(hUV t).2) hparamV
  have hκ:Continuous (fun t:T=>(t.1:ℝ)):=continuous_subtype_val.comp continuous_fst
  have hf:Continuous force:=by
    apply continuous_pi
    intro i
    let X:=fun s:T×ℝ=>((s.1.2:Fin N→E) i)+(3*ρ) •circleNormal s.2
    have hX:Continuous X:=by
      apply Continuous.add
      · exact (continuous_apply i).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
      · exact (circleNormal_continuous.comp continuous_snd).fun_const_smul (3*ρ)
    have hXin (s:T×ℝ):X s∈Ω:=by
      apply hinside s.1.2 s.1.2.property i
      simp only [X,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        circleNormal_norm,mul_one,abs_of_pos (by positivity : 0 < 3*ρ)]
      linarith
    let Y:=fun s:T×ℝ=>(s.1,(⟨X s,hXin s⟩:Ω))
    have hY:Continuous Y:=continuous_fst.prodMk (hX.subtype_mk hXin)
    have huCircle:Continuous (fun s:T×ℝ=>(fun t x => (d t).sumU x+(a t).φ x) s.1 (X s)):=by
      simpa only [Function.comp_def,Y] using hU.comp hY
    have hvCircle:Continuous (fun s:T×ℝ=>(fun t x => (d t).sumV x+(a t).ψ x) s.1 (X s)):=by
      simpa only [Function.comp_def,Y] using hV.comp hY
    have hguCircle:Continuous (fun s:T×ℝ=>DeGiorgi.smoothGradField ((fun t x => (d t).sumU x+(a t).φ x) s.1) (X s)):=by
      simpa only [Function.comp_def,Y] using hGU.comp hY
    have hgvCircle:Continuous (fun s:T×ℝ=>DeGiorgi.smoothGradField ((fun t x => (d t).sumV x+(a t).ψ x) s.1) (X s)):=by
      simpa only [Function.comp_def,Y] using hGV.comp hY
    change Continuous (fun t:T=>nonlinearForce p ((t.1:ℝ)*p)
      ((fun t x => (d t).sumU x+(a t).φ x) t) ((fun t x => (d t).sumV x+(a t).ψ x) t) ((t.2:Fin N→E) i) (3*ρ))
    exact nonlinearForce_continuous_of_joint_circle (fun _ :T=>p) (fun t=>(t.1:ℝ)*p)
      (fun t x => (d t).sumU x+(a t).φ x) (fun t x => (d t).sumV x+(a t).ψ x) (fun t=>(t.2:Fin N→E) i) (3*ρ)
      continuous_const (hκ.mul continuous_const) (fun _=>hP.trans_le hp)
      (fun t=>mul_pos (hk₀.trans_le t.1.property.1) (hP.trans_le hp))
      huCircle hvCircle hguCircle hgvCircle
  refine ⟨hf,?_⟩
  have hcu:Continuous (fun t:T=>canonicalOuterCoefficientU t.1):=
    (canonical_outer_coefficients_continuousOn_compact (k₁:=k₁) hk₀).1.domRestrict.comp continuous_fst
  have hcv:Continuous (fun t:T=>canonicalOuterCoefficientV t.1):=
    (canonical_outer_coefficients_continuousOn_compact (k₁:=k₁) hk₀).2.domRestrict.comp continuous_fst
  have hden:∀t:T,canonicalOuterCoefficientU t.1*canonicalOuterCoefficientV t.1≠0:=by
    intro t
    have hpos:=canonical_outer_coefficients_pos (hk₀.trans_le t.1.property.1)
    exact ne_of_gt (mul_pos hpos.1 hpos.2)
  apply continuous_pi
  intro i
  change Continuous (fun t:T=>(p^2/(canonicalOuterCoefficientU t.1*canonicalOuterCoefficientV t.1)) •force t i)
  exact (continuous_const.div (hcu.mul hcv) hden).fun_smul (continuous_apply i |>.comp hf)

end PlanarArxiv.Construction
