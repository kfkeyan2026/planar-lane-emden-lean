import PaperNonlinearSameBranchBackground
import NonlinearFixedPointMapContinuity
import PaperNonlinearActualFixedPoint
import NonlinearMapContraction
import NonlinearRescaledContinuity
import PaperActualParameterOperator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open Residual ProjectedLinear LinearInverse ProjectionCell Geometric Matching MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A single actual inverse family gives genuinely continuous nonlinear
corrections and multipliers on the same matching branch. Neither continuity
of the matching roots nor existence/continuity of the correction is assumed. -/
theorem actual_same_branch_nonlinear_fixed_points {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hcut:∀s,3*ρ ≤ s → χ s=0) :
    ∃P M:ℝ,0 < P ∧ 0 < M ∧ ∀p:ℝ,P ≤ p →
      ∀d:(Icc k₀ k₁ × K) → ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
      (∀t,(d t).p=p) → (∀t,(d t).κ=t.1) → (∀t,(d t).ξ=t.2) →
      (∀t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) t.2‖ ≤ 1) →
      ∃S:(Icc k₀ k₁ × K) → ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ]
        (((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin N×Fin 2→ℝ)),
      ∃z:(Icc k₀ k₁ × K) → (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      ∃c:(Icc k₀ k₁ × K) → (Fin N×Fin 2→ℝ),
      Continuous S ∧ Continuous z ∧ Continuous c ∧ ∀t,
        let a:=(Real.exp (-((d t).p*concentrationRate (d t).κ)))^η
        let F:=-(d t).closedResidual+closedNonlinearPair hb (d t).p ((d t).κ*(d t).p)
          (d t).hp (d t).hq (d t).closedV (d t).closedU (z t)
        ‖z t‖ ≤ M*a ∧ ‖(z t).1‖+‖(z t).2‖ ≤ 2*M*a ∧ 2*M*a ≤ 1/(d t).p ∧
        (S t F).1=z t ∧ (S t F).2=c t ∧
        (d t).Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
          (closedDatumExtension (z t).1) (closedDatumExtension (z t).2) (c t) ∧
        ∀z',‖z'‖ ≤ M*a →
          (S t (-(d t).closedResidual+closedNonlinearPair hb (d t).p ((d t).κ*(d t).p)
            (d t).hp (d t).hq (d t).closedV (d t).closedU z')).1=z' → z'=z t := by
  classical
  have hm2:2 < m:=by linarith
  have hηm':η < m-2:=by linarith
  have hsub:K ⊆ admissibleConfigurations N Ω := by
    intro ξ hξ
    refine ⟨fun i=>hinside ξ hξ i (mem_ball_self (by positivity)),?_⟩
    intro i j hij he
    have hi:ξ i∈ball (ξ i) (4*ρ):=mem_ball_self (by positivity)
    exact Set.disjoint_left.mp (hsep ξ hξ i j hij) hi (by simpa only [he] using hi)
  obtain ⟨G,hGc,hG,PI,hPI,hInv⟩:=actual_matching_solution_operator_continuous hΩ hb hgraph hholder hα₀ hα₀1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm' hχb hχ hnear hcut
  obtain ⟨PE,CL,hPE,hCL,hEst⟩:=actual_continuous_projected_uniform_estimate hΩ hb hgraph hholder hα₀ hα₀1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm' hχb hχ hnear hcut
  obtain ⟨PN,CN,hPN,hCN,hNon⟩:=actual_nonlinear_remainder_bounds (C₀:=1)
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm2 hm.le hρ hH hCg hCr (by norm_num) hK hinside
  obtain ⟨PR,CR,hPR,hCR,hRes⟩:=uniform_actual_residual_bound
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm2 hσ.le hη hη1 hηm hρ hH hCg hCr hK hinside hsep
  obtain ⟨PB,hPB,hBack⟩:=actual_same_branch_background_continuous hΩ hb hgraph hJ hk₀ hk hH hK hsub
  obtain ⟨PF,M,hPF,hM,hFix⟩:=uniform_closed_weighted_fixed_point (C₀:=1)
    hk₀ hk hη (by norm_num) hCL.le hCR.le hCN.le
  obtain ⟨PS,hPS,hSmall⟩:=actual_concentration_contraction_threshold
    (M:=M) (D:=4*CL*CN*M) (C₀:=1) hk₀ hk hη hM (by positivity) (by norm_num)
  refine ⟨PI+PE+PN+PR+PB+PF+PS,M,by positivity,hM,?_⟩
  intro p hp d hdp hdk hdx htube
  have hpI:PI ≤ p:=by linarith
  have hpE:PE ≤ p:=by linarith
  have hpN:PN ≤ p:=by linarith
  have hpR:PR ≤ p:=by linarith
  have hpB:PB ≤ p:=by linarith
  have hpF:PF ≤ p:=by linarith
  have hpS:PS ≤ p:=by linarith
  let T:=Icc k₀ k₁ × K
  let X:=(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)
  obtain ⟨A,B,Q,_hAc,_hBc,_hQc,_hAB,_hQ,hSc,hSpec⟩:=hInv p hpI d hdp hdk hdx htube
  let S:T → X →L[ℝ] (X×(Fin N×Fin 2→ℝ)):=fun t=>finiteSolutionOperator G
    (ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) (A t))
    (ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) (B t))
    (finiteClosedSource (Q t)) (finiteClosedOrthogonality hΩ hb (Q t))
  let L:T → X →L[ℝ] X:=fun t=>(ContinuousLinearMap.fst ℝ X (Fin N×Fin 2→ℝ)).comp (S t)
  let w:T → E → ℝ:=fun t=>residualWeight σ
    (fun j=>Real.exp (-((d t).p*concentrationRate (d t).κ+((d t).z j).1))) (d t).ξ
  let a:T → ℝ:=fun t=>(Real.exp (-((d t).p*concentrationRate (d t).κ)))^η
  have ha:∀t,0 < a t:=fun _=>Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hL:∀t f,‖L t f‖ ≤ CL*(d t).p*pairWeightedSize (w t) f := by
    intro t f
    have hs:=hSpec t f.1 f.2
    have hh:‖(S t f).1.1‖+‖(S t f).1.2‖ ≤ CL*(d t).p*pairWeightedSize (w t) f := by
      simpa only [closedDatum_starGauge_one hb,ActualLinearBackground.forcingSize,
        pairWeightedSize,closedWeightedSize,Prod.eta] using
        (hEst (d t) (by simpa only [hdp t] using hpE)
          (closedDatumExtension f.1) (closedDatumExtension f.2)
          (closedDatumExtension (S t f).1.1) (closedDatumExtension (S t f).1.2) (S t f).2
          (closedDatumExtension f.1).continuous.continuousOn
          (closedDatumExtension f.2).continuous.continuousOn hs).2
    have hn:‖L t f‖ ≤ ‖(S t f).1.1‖+‖(S t f).1.2‖ := by
      change ‖(S t f).1‖ ≤ _
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    exact hn.trans hh
  have hNL (t:T):NonlinearRemainderEstimates Ω (w t) (closedDatumExtension (d t).closedV)
      (closedDatumExtension (d t).closedU) (d t).p ((d t).κ*(d t).p) CN 1:=
    (d t).nonlinear_closed_estimates (hNon (d t) (by simpa only [hdp t] using hpN)).2.2
  have hR (t:T):pairWeightedSize (w t) (d t).closedResidual ≤ CR*a t/(d t).p := by
    rw [(d t).closedResidual_size]
    exact ((hRes (d t).p (d t).κ (by simpa only [hdp t] using hpR) (d t).hκ).2.2
      (d t).hp (d t).hq (d t).ξ (d t).hξ (d t).z (d t).hz (d t).RU (d t).RV (d t).hspec
      (d t).hmatch (fun i x hx=>⟨(d t).herr i x hx,(d t).hrem i x hx⟩)).2.2
  have hExist (t:T):∃z:X,‖z‖ ≤ M*a t ∧ ‖z.1‖+‖z.2‖ ≤ 2*M*a t ∧
      L t (-(d t).closedResidual+closedNonlinearPair hb (d t).p ((d t).κ*(d t).p)
        (d t).hp (d t).hq (d t).closedV (d t).closedU z)=z ∧
      ∀z',‖z'‖ ≤ M*a t → L t (-(d t).closedResidual+closedNonlinearPair hb (d t).p
        ((d t).κ*(d t).p) (d t).hp (d t).hq (d t).closedV (d t).closedU z')=z' → z'=z := by
    exact ((hFix (d t).p (d t).κ (by simpa only [hdp t] using hpF) (d t).hκ
      (d t).hp (d t).hq).2 Ω hb (w t) (d t).closedV (d t).closedU (hNL t)
      (L t) (d t).closedResidual (hL t) (hR t))
  choose z hz hzsum hzfix hzunique using hExist
  have hrad (t:T):2*M*a t ≤ 1/(d t).p:=
    (hFix (d t).p (d t).κ (by simpa only [hdp t] using hpF) (d t).hκ (d t).hp (d t).hq).1
  have hsmall (t:T):4*CL*CN*(d t).p^2*(M*a t) ≤ 1/2 := by
    have hh:=(hSmall (d t).p (d t).κ (by simpa only [hdp t] using hpS) (d t).hκ).2.2
    dsimp [a]
    nlinarith [hh]
  obtain ⟨hUcont,hVcont,hRcont⟩:=hBack p hpB d hdp hdk hdx htube
  have hpc:Continuous (fun t:T=>(d t).p):=by simpa only [hdp] using (continuous_const:Continuous (fun _:T=>p))
  have hκc:Continuous (fun t:T=>(d t).κ):=by
    simpa only [hdk,Function.comp_def] using (continuous_subtype_val.comp continuous_fst : Continuous (fun t:T=>(t.1:ℝ)))
  have hLc:Continuous L:=continuous_const.clm_comp hSc
  have hTC:=closed_fixed_point_map_joint_continuous hb (fun t:T=>(d t).p)
    (fun t=>(d t).κ*(d t).p) (fun t=>(d t).hp) (fun t=>(d t).hq)
    (fun t=>(d t).closedV) (fun t=>(d t).closedU) (fun t=>(d t).closedResidual) L
    hpc (hκc.mul hpc) hVcont hUcont hRcont hLc
  have hrate:Continuous (fun t:T=>concentrationRate (d t).κ):=
    hκc.div (continuous_const.mul (continuous_const.add hκc)) (fun t=>by
      have ht:0 < (d t).κ:=hk₀.trans_le (d t).hκ.1
      positivity)
  have hac:Continuous a:=(Real.continuous_exp.comp (hpc.mul hrate).neg).rpow_const
    (fun _=>Or.inl (Real.exp_ne_zero _))
  have hzc:Continuous z:=continuous_iff_continuousAt.mpr (fun t₀=>
    varying_radius_fixed_points_continuousAt ha hac.continuousAt hz hzfix
      (fun t v v' hv hv'=>actual_weighted_nonlinear_map_half_contraction hb (d t).hp (d t).hq
        hCL.le hCN.le (mul_pos hM (ha t)) (by simpa only [mul_assoc] using hrad t)
        (d t).closedV (d t).closedU (hNL t) (L t) (d t).closedResidual (hL t) (hsmall t) v v' hv hv')
      hTC.continuousAt)
  let F:T → X:=fun t=>-(d t).closedResidual+closedNonlinearPair hb (d t).p ((d t).κ*(d t).p)
    (d t).hp (d t).hq (d t).closedV (d t).closedU (z t)
  have hFc:Continuous F:=hRcont.neg.add (closedNonlinearPair_family_continuous hb
    (fun t:T=>(d t).p) (fun t=>(d t).κ*(d t).p) (fun t=>(d t).hp) (fun t=>(d t).hq)
    (fun t=>(d t).closedV) (fun t=>(d t).closedU) z hpc (hκc.mul hpc) hVcont hUcont hzc)
  refine ⟨S,z,(fun t=>(S t (F t)).2),hSc,hzc,(hSc.clm_apply hFc).snd,?_⟩
  intro t
  have hfixed:(S t (F t)).1=z t:=hzfix t
  refine ⟨hz t,hzsum t,hrad t,hfixed,rfl,?_,?_⟩
  · have hs:=hSpec t (F t).1 (F t).2
    simp only [Prod.eta] at hs
    change (d t).Solution χ (closedDatumExtension (F t).1) (closedDatumExtension (F t).2)
      (closedDatumExtension (S t (F t)).1.1) (closedDatumExtension (S t (F t)).1.2) (S t (F t)).2 at hs
    rw [hfixed] at hs
    exact hs
  · intro z' hz' hfix
    exact hzunique t z' hz' hfix

end PlanarArxiv.Construction
