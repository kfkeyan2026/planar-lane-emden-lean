import ConstructedNondegenerateMatrix
import ConstructedNondegenerateOriginalStatement
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperContinuousDirichletRegularity
import PaperConstructedNondegenerateChosenFamily
import PaperUniqueReducedZeroOriginalStatement
import PaperConstructedNondegenerateActualConclusion
import PaperConstructedNondegenerateOriginalFamily

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ReducedC1 ReducedEquations Nondegenerate
local notation "E" => EuclideanSpace ℝ (Fin 2)

def FullOriginalNondegenerateSupply {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (k₀ k₁ m η:ℝ) (ξstar:Fin N→E) : Prop :=
    ∃R ρ:ℝ,∃χ:ℝ→ℝ,∃H Cg P Ccorr C D:ℝ,
      0<R ∧0<ρ ∧0≤H ∧0<Cg ∧0<P ∧0<Ccorr ∧0<C ∧0<D ∧
      IsCompact (closedBall ξstar R) ∧Convex ℝ (closedBall ξstar R) ∧
      closedBall ξstar R⊆admissibleConfigurations N Ω ∧
      ContDiff ℝ ∞ χ ∧(∀s,|χ s|≤1) ∧
      (∀s,0 ≤ s → s ≤ ρ → χ s=1) ∧(∀s,2*ρ ≤ s → χ s=0) ∧
      (∀s,χ s∈Icc (0:ℝ) 1) ∧(∀ᶠs in 𝓝 (0:ℝ),χ s=1) ∧
      (∀ξ∈closedBall ξstar R,∀i,ball (ξ i) (4*ρ)⊆Ω) ∧
      (∀ξ∈closedBall ξstar R,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
      ∃hχ:ContDiff ℝ 2 χ,
      ∃G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ),
        IsCompactOperator G ∧ClosedDirichletGraph G ∧
      ∃A:(p:ℝ)→P≤p→ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ
          (closedBall ξstar R),
        ∀p(hp:P≤p),Nonempty (NondegenerateActualFamily (A p hp) G hχ) ∧
        ∃Ξ:Icc k₀ k₁→closedBall ξstar R,∃U V:Icc k₀ k₁→E→ℝ,
          Continuous Ξ ∧
          (∀κ,U κ=(fun x=>((A p hp).d (κ,Ξ κ)).sumU x+((A p hp).a (κ,Ξ κ)).φ x) ∧
            V κ=(fun x=>((A p hp).d (κ,Ξ κ)).sumV x+((A p hp).a (κ,Ξ κ)).ψ x)) ∧
          (∀κ,ContDiffOn ℝ 1 (U κ) (closure Ω) ∧ContDiffOn ℝ 1 (V κ) (closure Ω)) ∧
          (∀κ,(Ξ κ:Fin N→E)∈interior (closedBall ξstar R) ∧
            (A p hp).ambientForce κ (Ξ κ)=0 ∧
            (∃!x:ball ξstar R,(A p hp).ambientForce κ x=0) ∧
            (∃M:(Fin N→E)≃L[ℝ](Fin N→E),
              M.toContinuousLinearMap=fderiv ℝ ((A p hp).ambientForce κ) (Ξ κ)) ∧
            (∀j,nonlinearForce p ((κ:ℝ)*p) (U κ) (V κ) ((Ξ κ:Fin N→E) j) (3*ρ)=0) ∧
            (∀j:Fin N×Fin 2,((A p hp).a (κ,Ξ κ)).c j=0) ∧
            ‖(Ξ κ:Fin N→E)-ξstar‖≤D*Real.log p/p ∧
              ‖WithLp.toLp 2 (Ξ κ:Fin N→E)-WithLp.toLp 2 ξstar‖≤D*Real.log p/p) ∧
          (∀κ:Icc k₀ k₁,OriginalDirichletNondegenerate Ω p ((κ:ℝ)*p) (U κ) (V κ) ∧
            (∀x∈Ω,0<U κ x ∧0<V κ x) ∧
            (∀x∈Ω,-Laplacian.laplacian (U κ) x=(V κ x)^p ∧
              -Laplacian.laplacian (V κ) x=(U κ x)^((κ:ℝ)*p))) ∧
          ∀κ₀:Icc k₀ k₁,∀ε>0,∀ᶠκ in 𝓝 κ₀,∀x∈closure Ω,
            |U κ x-U κ₀ x|+
            ‖fderivWithin ℝ (U κ) (closure Ω) x-fderivWithin ℝ (U κ₀) (closure Ω) x‖+
            (|V κ x-V κ₀ x|+
            ‖fderivWithin ℝ (V κ) (closure Ω) x-fderivWithin ℝ (V κ₀) (closure Ω) x‖)<ε

/-- Full original theorem: original configuration assumptions internally
construct the same positive solution and prove its nonsymmetric weak and
classical Dirichlet nondegeneracy and fixed-parameter local isolation.
Every threshold is chosen before p and kappa. -/
theorem actual_original_constructed_nondegenerate_with_parameters {N:ℕ} [NeZero N] {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) (hconn:IsPreconnected Ω)
    {k₀ k₁ m l u σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2+σ < m) (hσ:0<σ) (hσ2:σ≤2)
    (hη:0<η) (hη1:η<1) (hηm : η ≤ m-2-σ)
    {ξstar:Fin N→E} (ha:ξstar∈admissibleConfigurations N Ω)
    (L:(Fin N→E)≃L[ℝ](Fin N→E))
    (hHess:HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit:canonicalInteractionGradient hΩ hb hg ξstar=0) :
    FullOriginalNondegenerateSupply hΩ hb hg k₀ k₁ m η ξstar := by
  obtain ⟨R,ρ,χ,H,Cg,P₀,Ccorr,C,D,hR,hρ,hH,hCg,hP₀,hCc,hC,hD,hK,hConv,hsub,
    hχinf,hχb,hχone,hχcut,hχ01,hnear,hinside,hsep,hχ,G,hGc,hG,A₀,hA₀⟩:=
    original_nondegenerate_family_with_parameters hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hσ hσ2
      hη hη1 hηm ha L hHess hcrit
  obtain ⟨P₁,_hP₁,hFull⟩:=actual_family_full_nondegeneracy hΩ hb hg hholder hα₀ hα₀1 hconn hJ hk₀ hk hm
    hρ hH hCg.le hCc hK hsub hinside hsep hσ hσ2 hη hη1 hηm hχ01 hχ hnear hχone hχcut
  let P:=max P₀ P₁
  let A:(p:ℝ)→P≤p→ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ
      (closedBall ξstar R):=fun p hp=>A₀ p ((le_max_left _ _).trans hp)
  refine ⟨R,ρ,χ,H,Cg,P,Ccorr,C,D,hR,hρ,hH,hCg,hP₀.trans_le (le_max_left _ _),hCc,hC,hD,
    hK,hConv,hsub,hχinf,hχb,hχone,hχcut,hχ01,hnear,hinside,hsep,hχ,G,hGc,hG,A,?_⟩
  intro p hp
  obtain ⟨⟨B⟩,Ξ,U,V,hΞ,hUV,hUVc,hSelected,hContinuous⟩:=hA₀ p ((le_max_left _ _).trans hp)
  refine ⟨⟨B⟩,Ξ,U,V,hΞ,hUV,hUVc,hSelected,?_,hContinuous⟩
  intro κ
  obtain ⟨hinterior,_hzero,_hunique,⟨M,hM⟩,_hraw,hcoeff,_hrate⟩:=hSelected κ
  have hci:((A p hp).a (κ,Ξ κ)).c=0:=funext hcoeff
  have hFi:Function.Injective (fderiv ℝ ((A p hp).ambientForce κ) (Ξ κ)):=by
    rw [←hM]
    exact M.injective
  have hh:=hFull p ((le_max_right _ _).trans hp) (A p hp) G hGc hG B κ (Ξ κ)
    hinterior hci hFi
  simpa only [(hUV κ).1,(hUV κ).2] using hh

/-- Parameter-free original endpoint. Actual matching, correction, the
unique reduced zero, tangent inverses and all analytic conclusions are
constructed from the original nondegenerate configuration hypothesis. -/
theorem actual_original_constructed_nondegenerate {N:ℕ} [NeZero N] {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) (hconn:IsPreconnected Ω)
    {k₀ k₁:ℝ} (hk₀:0<k₀) (hk:k₀≤k₁)
    {ξstar:Fin N→E} (ha:ξstar∈admissibleConfigurations N Ω)
    (L:(Fin N→E)≃L[ℝ](Fin N→E))
    (hHess:HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit:canonicalInteractionGradient hΩ hb hg ξstar=0) :
    ∃m η:ℝ,2 < m ∧0<η ∧η<1 ∧ FullOriginalNondegenerateSupply hΩ hb hg k₀ k₁ m η ξstar := by
  obtain ⟨m,l,u,σ,η,hJ,hm0,hm,hσ,hσ2,hη,hη1,hηm⟩:=construction_parameter_selection hk₀ hk
  exact ⟨m,η,hm0,hη,hη1,actual_original_constructed_nondegenerate_with_parameters
    hΩ hb hg hholder hα₀ hα₀1 hconn hJ hk₀ hk hm hσ hσ2 hη hη1 hηm ha L hHess hcrit⟩

end PlanarArxiv.Construction
