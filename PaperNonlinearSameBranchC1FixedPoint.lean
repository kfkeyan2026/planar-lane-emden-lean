import PaperNonlinearSameBranchFixedPoint
import PaperCoupledC1Continuity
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
open RadialPower RadialPower.ProjectedLinear RadialPower.NonlinearFixedPoint
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open Residual ProjectedLinear LinearInverse ProjectionCell Geometric Matching MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The same existent nonlinear fixed point and shared multipliers have true
closed-domain C1 parameter continuity. The actual coupled PDE supplies the
first-derivative estimate; no derivative continuity is an input. -/
theorem actual_same_branch_nonlinear_fixed_points_C1 {N:ℕ} {Ω:Set E}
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
      Continuous S ∧ Continuous z ∧ Continuous c ∧ (∀t,
        let a:=(Real.exp (-((d t).p*concentrationRate (d t).κ)))^η
        let F:=-(d t).closedResidual+closedNonlinearPair hb (d t).p ((d t).κ*(d t).p)
          (d t).hp (d t).hq (d t).closedV (d t).closedU (z t)
        ‖z t‖ ≤ M*a ∧ ‖(z t).1‖+‖(z t).2‖ ≤ 2*M*a ∧ 2*M*a ≤ 1/(d t).p ∧
        (S t F).1=z t ∧ (S t F).2=c t ∧
        (d t).Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
          (closedDatumExtension (z t).1) (closedDatumExtension (z t).2) (c t) ∧
        ∀z',‖z'‖ ≤ M*a →
          (S t (-(d t).closedResidual+closedNonlinearPair hb (d t).p ((d t).κ*(d t).p)
            (d t).hp (d t).hq (d t).closedV (d t).closedU z')).1=z' → z'=z t) ∧ ∀t₀:Icc k₀ k₁ × K,
      (∀t,ContDiffOn ℝ 1 (closedDatumExtension (z t).1) (closure Ω) ∧
        ContDiffOn ℝ 1 (closedDatumExtension (z t).2) (closure Ω)) ∧
      ∀ε>0,∀ᶠt in 𝓝 t₀,∀x∈closure Ω,
        |closedDatumExtension (z t).1 x-closedDatumExtension (z t₀).1 x|+
        ‖fderivWithin ℝ (closedDatumExtension (z t).1) (closure Ω) x-
          fderivWithin ℝ (closedDatumExtension (z t₀).1) (closure Ω) x‖+
        (|closedDatumExtension (z t).2 x-closedDatumExtension (z t₀).2 x|+
        ‖fderivWithin ℝ (closedDatumExtension (z t).2) (closure Ω) x-
          fderivWithin ℝ (closedDatumExtension (z t₀).2) (closure Ω) x‖)<ε := by
  classical
  have hηm':η < m-2:=by linarith
  have hsub:K ⊆ admissibleConfigurations N Ω := by
    intro ξ hξ
    refine ⟨fun i=>hinside ξ hξ i (mem_ball_self (by positivity)),?_⟩
    intro i j hij he
    have hi:ξ i∈ball (ξ i) (4*ρ):=mem_ball_self (by positivity)
    exact Set.disjoint_left.mp (hsep ξ hξ i j hij) hi (by simpa only [he] using hi)
  obtain ⟨PF,M,hPF,hM,hFix⟩:=actual_same_branch_nonlinear_fixed_points hΩ hb hgraph hholder hα₀ hα₀1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hcut
  obtain ⟨G,_hGc,_hG,PI,hPI,hInv⟩:=actual_matching_solution_operator_continuous hΩ hb hgraph hholder hα₀ hα₀1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm' hχb hχ hnear hcut
  obtain ⟨PB,hPB,hBack⟩:=actual_same_branch_background_continuous hΩ hb hgraph hJ hk₀ hk hH hK hsub
  refine ⟨PF+PI+PB,M,by positivity,hM,?_⟩
  intro p hp d hdp hdk hdx htube
  obtain ⟨S,z,c,hSc,hzc,hcc,hpoint⟩:=hFix p (by linarith) d hdp hdk hdx htube
  obtain ⟨A,B,Q,hAc,hBc,hQc,hAB,hQ,_hSc',_hSpec⟩:=hInv p (by linarith) d hdp hdk hdx htube
  obtain ⟨hUc,hVc,hRc⟩:=hBack p (by linarith) d hdp hdk hdx htube
  let T:=Icc k₀ k₁ × K
  have hpc:Continuous (fun t:T=>(d t).p):=by
    simpa only [hdp] using (continuous_const:Continuous (fun _:T=>p))
  have hκc:Continuous (fun t:T=>(d t).κ):=by
    simpa only [hdk,Function.comp_def] using (continuous_subtype_val.comp continuous_fst : Continuous (fun t:T=>(t.1:ℝ)))
  let F:T → (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ):=fun t=>-(d t).closedResidual+
    closedNonlinearPair hb (d t).p ((d t).κ*(d t).p) (d t).hp (d t).hq
      (d t).closedV (d t).closedU (z t)
  have hFc:Continuous F:=hRc.neg.add (closedNonlinearPair_family_continuous hb
    (fun t:T=>(d t).p) (fun t=>(d t).κ*(d t).p) (fun t=>(d t).hp) (fun t=>(d t).hq)
    (fun t=>(d t).closedV) (fun t=>(d t).closedU) z hpc (hκc.mul hpc) hVc hUc hzc)
  refine ⟨S,z,c,hSc,hzc,hcc,hpoint,?_⟩
  intro t₀
  exact continuous_coupled_family_C1_continuousAt hΩ hb hgraph A B (fun t=>(F t).1) (fun t=>(F t).2)
    (fun t=>(z t).1) (fun t=>(z t).2) Q c
    (fun t=>(d t).potentialU) (fun t=>(d t).potentialV) (fun t=>(d t).testingWeight χ)
    (fun t x=>(hAB t x).1) (fun t x=>(hAB t x).2) hQ
    (fun t=>(hpoint t).2.2.2.2.2.1)
    hAc.continuousAt hBc.continuousAt hFc.fst.continuousAt hFc.snd.continuousAt
    hzc.fst.continuousAt hzc.snd.continuousAt (fun j=>(hQc j).continuousAt) hcc.continuousAt

end PlanarArxiv.Construction
