import UniqueReducedZeroOriginalStatement
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperUniqueReducedZeroActualSelection
import UniqueReducedZeroClosedC1Composition
import PaperReducedActualForceZero
import ConstructionParameterSelection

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
open Matching MatchingGreen LinearInverse ProjectionCell Geometric NonlinearFixedPoint
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ReducedC1 ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Complete original unique reduced zero corollary, with literal original
force, its actual derivative, vanishing multipliers and closed-domain C1
continuity of the same selected solution family. -/
theorem actual_original_unique_reduced_zero_with_parameters {N:ℕ} [NeZero N] {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2+σ < m) (hσ:0<σ) (hσ2:σ≤2)
    (hη:0<η) (hη1:η<1) (hηm:η ≤ m-2-σ)
    {ξstar:Fin N→E} (ha:ξstar∈admissibleConfigurations N Ω)
    (L:(Fin N→E)≃L[ℝ](Fin N→E))
    (hHess:HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit:canonicalInteractionGradient hΩ hb hg ξstar=0) :
    ∃R ρ:ℝ,∃χ:ℝ→ℝ,∃H Cg P Ccorr C D:ℝ,
      0<R ∧ 0<ρ ∧ 0≤H ∧ 0<Cg ∧ 0<P ∧ 0<Ccorr ∧ 0<C ∧ 0<D ∧
      IsCompact (closedBall ξstar R) ∧ Convex ℝ (closedBall ξstar R) ∧
      closedBall ξstar R⊆admissibleConfigurations N Ω ∧
      ContDiff ℝ ∞ χ ∧ (∀s,|χ s|≤1) ∧
      (∀s,0 ≤ s → s ≤ ρ → χ s=1) ∧ (∀s,2*ρ ≤ s → χ s=0) ∧
      (∀s,χ s∈Icc (0:ℝ) 1) ∧ (∀ᶠs in 𝓝 (0:ℝ),χ s=1) ∧
      (∀ξ∈closedBall ξstar R,∀i,ball (ξ i) (4*ρ)⊆Ω) ∧
      (∀ξ∈closedBall ξstar R,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
      ∃A:(p:ℝ)→P≤p→ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ
          (closedBall ξstar R),
        IsOpen (ball ξstar R) ∧ Convex ℝ (ball ξstar R) ∧ ξstar∈ball ξstar R ∧
        ∀p(hp:P≤p),∃z:Icc k₀ k₁→closedBall ξstar R,
          ∃U:Icc k₀ k₁→E→ℝ,∃V:Icc k₀ k₁→E→ℝ,
          Continuous z ∧ Continuous (fun κ=>(z κ:Fin N→E)) ∧
          (∀κ,U κ=(fun x=>((A p hp).d (κ,z κ)).sumU x+((A p hp).a (κ,z κ)).φ x) ∧
            V κ=(fun x=>((A p hp).d (κ,z κ)).sumV x+((A p hp).a (κ,z κ)).ψ x)) ∧
          (∀κ,ContDiffOn ℝ 1 (U κ) (closure Ω) ∧ ContDiffOn ℝ 1 (V κ) (closure Ω)) ∧
          (∀κ,(z κ:Fin N→E)∈ball ξstar R ∧ (A p hp).ambientForce κ (z κ)=0 ∧
            (∃!x:ball ξstar R,(A p hp).ambientForce κ x=0) ∧
            (∃M:(Fin N→E)≃L[ℝ](Fin N→E),
              M.toContinuousLinearMap=fderiv ℝ ((A p hp).ambientForce κ) (z κ)) ∧
            (∀j,nonlinearForce p ((κ:ℝ)*p) (U κ) (V κ) ((z κ:Fin N→E) j) (3*ρ)=0) ∧
            (∀j:Fin N×Fin 2,((A p hp).a (κ,z κ)).c j=0) ∧
            ‖(z κ:Fin N→E)-ξstar‖≤D*Real.log p/p ∧
              ‖WithLp.toLp 2 (z κ:Fin N→E)-WithLp.toLp 2 ξstar‖≤D*Real.log p/p) ∧
          ∀κ₀:Icc k₀ k₁,∀ε>0,∀ᶠκ in 𝓝 κ₀,∀x∈closure Ω,
            |U κ x-U κ₀ x|+
            ‖fderivWithin ℝ (U κ) (closure Ω) x-fderivWithin ℝ (U κ₀) (closure Ω) x‖+
            (|V κ x-V κ₀ x|+
            ‖fderivWithin ℝ (V κ) (closure Ω) x-fderivWithin ℝ (V κ₀) (closure Ω) x‖)<ε := by
  classical
  obtain ⟨R,ρ,χ,H,Cg,PG,Ccorr,C,D,hR,hρ,hH,hCg,hPG,hCc,hC,hD,hK,hConv,hsub,
    hχinf,hχb,hχone,hχcut,hχ01,hnear,hinside,hsep,A₀,hA⟩:=
    actual_nondegenerate_unique_zero_selection hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hσ hσ2
      hη hη1 hηm ha L hHess hcrit
  obtain ⟨PZ,_hPZ,hZero⟩:=actual_nonlinear_force_zero_iff_uniform
    (hΩ:=hΩ) (hb:=hb) (hgraph:=hg) (K:=closedBall ξstar R) (C:=Ccorr)
    hk₀ hk hH hρ hCg.le hCg.le (by linarith : 2 < m) hη hCc.le
    (hχinf.of_le (by norm_num)) hnear hχ01 hχcut
  let P:=max PG PZ
  have hP:0<P:=hPG.trans_le (le_max_left _ _)
  let A:(p:ℝ)→P≤p→ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ
      (closedBall ξstar R):=fun p hp=>A₀ p ((le_max_left _ _).trans hp)
  refine ⟨R,ρ,χ,H,Cg,P,Ccorr,C,D,hR,hρ,hH,hCg,hP,hCc,hC,hD,hK,hConv,hsub,
    hχinf,hχb,hχone,hχcut,hχ01,hnear,hinside,hsep,A,isOpen_ball,convex_ball _ _,
    mem_ball_self hR,?_⟩
  intro p hp
  obtain ⟨z,hz,hball,hzero,huniq,hinv,hrate⟩:=hA p ((le_max_left _ _).trans hp)
  let U:=fun κ x=>((A p hp).d (κ,z κ)).sumU x+((A p hp).a (κ,z κ)).φ x
  let V:=fun κ x=>((A p hp).d (κ,z κ)).sumV x+((A p hp).a (κ,z κ)).ψ x
  have hraw (κ:Icc k₀ k₁) (j:Fin N):
      nonlinearForce p ((κ:ℝ)*p) (U κ) (V κ) ((z κ:Fin N→E) j) (3*ρ)=0 := by
    have hco:=canonical_outer_coefficients_pos (hk₀.trans_le κ.property.1)
    have hc:p^2/(canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ)≠0:=
      div_ne_zero (pow_ne_zero 2 (hP.trans_le hp).ne') (mul_ne_zero hco.1.ne' hco.2.ne')
    have hh:=congrFun (hzero κ) j
    change (p^2/(canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ)) •
      nonlinearForce p ((κ:ℝ)*p) (U κ) (V κ) ((z κ:Fin N→E) j) (3*ρ)=0 at hh
    exact (smul_eq_zero.mp hh).resolve_left hc
  refine ⟨z,U,V,hz,continuous_subtype_val.comp hz,fun _=>⟨rfl,rfl⟩,
    fun κ=>⟨((A p hp).a (κ,z κ)).correctedU_C1,((A p hp).a (κ,z κ)).correctedV_C1⟩,?_,?_⟩
  · intro κ
    have hzambient:(A p hp).ambientForce κ (z κ)=0:=
      ((A p hp).normalizedForce_eq_ambientForce κ (z κ)).symm.trans (hzero κ)
    have hunique:∃!x:ball ξstar R,(A p hp).ambientForce κ x=0 := by
      refine ⟨⟨z κ,hball κ⟩,hzambient,?_⟩
      intro x hx
      let xK:closedBall ξstar R:=⟨x,ball_subset_closedBall x.property⟩
      have hxK:(A p hp).normalizedForce (κ,xK)=0:=
        ((A p hp).normalizedForce_eq_ambientForce κ xK).trans hx
      exact Subtype.ext (congrArg (fun y:closedBall ξstar R=>(y:Fin N→E)) (huniq κ xK hxK))
    have hc:∀j:Fin N×Fin 2,((A p hp).a (κ,z κ)).c j=0 := by
      intro j
      have hh:=hZero ((A p hp).d (κ,z κ))
        (by rw [(A p hp).hdp]; exact (le_max_right _ _).trans hp)
        (hinside _ ((A p hp).d (κ,z κ)).hξ)
        (hsep _ ((A p hp).d (κ,z κ)).hξ) ((A p hp).a (κ,z κ)) j.1
      apply hh.mp _ j.2
      simpa only [(A p hp).hdp,(A p hp).hdk,(A p hp).hdx] using hraw κ j.1
    exact ⟨hball κ,hzambient,hunique,hinv κ (z κ),hraw κ,hc,hrate κ⟩
  · exact uniform_closed_C1_along_selected_centers (closure Ω)
      (fun t x=>((A p hp).d t).sumU x+((A p hp).a t).φ x)
      (fun t x=>((A p hp).d t).sumV x+((A p hp).a t).ψ x)
      z hz (A p hp).solution_C1_continuous

/-- Original corollary with all auxiliary shooting and decay parameters
chosen internally from the given positive compact kappa interval. -/
theorem actual_original_unique_reduced_zero {N:ℕ} [NeZero N] {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁:ℝ} (hk₀:0<k₀) (hk:k₀≤k₁)
    {ξstar:Fin N→E} (ha:ξstar∈admissibleConfigurations N Ω)
    (L:(Fin N→E)≃L[ℝ](Fin N→E))
    (hHess:HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit:canonicalInteractionGradient hΩ hb hg ξstar=0) :
    ∃m η:ℝ,2 < m ∧ 0<η ∧ η<1 ∧
    ∃R ρ:ℝ,∃χ:ℝ→ℝ,∃H Cg P Ccorr C D:ℝ,
      0<R ∧ 0<ρ ∧ 0≤H ∧ 0<Cg ∧ 0<P ∧ 0<Ccorr ∧ 0<C ∧ 0<D ∧
      IsCompact (closedBall ξstar R) ∧ Convex ℝ (closedBall ξstar R) ∧
      closedBall ξstar R⊆admissibleConfigurations N Ω ∧
      ContDiff ℝ ∞ χ ∧ (∀s,|χ s|≤1) ∧
      (∀s,0 ≤ s → s ≤ ρ → χ s=1) ∧ (∀s,2*ρ ≤ s → χ s=0) ∧
      (∀s,χ s∈Icc (0:ℝ) 1) ∧ (∀ᶠs in 𝓝 (0:ℝ),χ s=1) ∧
      (∀ξ∈closedBall ξstar R,∀i,ball (ξ i) (4*ρ)⊆Ω) ∧
      (∀ξ∈closedBall ξstar R,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
      ∃A:(p:ℝ)→P≤p→ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ
          (closedBall ξstar R),
        IsOpen (ball ξstar R) ∧ Convex ℝ (ball ξstar R) ∧ ξstar∈ball ξstar R ∧
        ∀p(hp:P≤p),∃z:Icc k₀ k₁→closedBall ξstar R,
          ∃U:Icc k₀ k₁→E→ℝ,∃V:Icc k₀ k₁→E→ℝ,
          Continuous z ∧ Continuous (fun κ=>(z κ:Fin N→E)) ∧
          (∀κ,U κ=(fun x=>((A p hp).d (κ,z κ)).sumU x+((A p hp).a (κ,z κ)).φ x) ∧
            V κ=(fun x=>((A p hp).d (κ,z κ)).sumV x+((A p hp).a (κ,z κ)).ψ x)) ∧
          (∀κ,ContDiffOn ℝ 1 (U κ) (closure Ω) ∧ ContDiffOn ℝ 1 (V κ) (closure Ω)) ∧
          (∀κ,(z κ:Fin N→E)∈ball ξstar R ∧ (A p hp).ambientForce κ (z κ)=0 ∧
            (∃!x:ball ξstar R,(A p hp).ambientForce κ x=0) ∧
            (∃M:(Fin N→E)≃L[ℝ](Fin N→E),
              M.toContinuousLinearMap=fderiv ℝ ((A p hp).ambientForce κ) (z κ)) ∧
            (∀j,nonlinearForce p ((κ:ℝ)*p) (U κ) (V κ) ((z κ:Fin N→E) j) (3*ρ)=0) ∧
            (∀j:Fin N×Fin 2,((A p hp).a (κ,z κ)).c j=0) ∧
            ‖(z κ:Fin N→E)-ξstar‖≤D*Real.log p/p ∧
              ‖WithLp.toLp 2 (z κ:Fin N→E)-WithLp.toLp 2 ξstar‖≤D*Real.log p/p) ∧
          ∀κ₀:Icc k₀ k₁,∀ε>0,∀ᶠκ in 𝓝 κ₀,∀x∈closure Ω,
            |U κ x-U κ₀ x|+
            ‖fderivWithin ℝ (U κ) (closure Ω) x-fderivWithin ℝ (U κ₀) (closure Ω) x‖+
            (|V κ x-V κ₀ x|+
            ‖fderivWithin ℝ (V κ) (closure Ω) x-fderivWithin ℝ (V κ₀) (closure Ω) x‖)<ε := by
  obtain ⟨m,l,u,σ,η,hJ,hm0,hm,hσ,hσ2,hη,hη1,hηm⟩:=
    construction_parameter_selection hk₀ hk
  refine ⟨m,η,hm0,hη,hη1,?_⟩
  exact actual_original_unique_reduced_zero_with_parameters hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm
    hσ hσ2 hη hη1 hηm ha L hHess hcrit

end PlanarArxiv.Construction
