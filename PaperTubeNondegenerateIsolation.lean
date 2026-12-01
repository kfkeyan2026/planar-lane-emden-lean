import PaperTubeUniquenessActualRigidity
import PaperTubeUniquenessConstructedMembership
import PaperUniqueReducedZeroOriginalStatement
import TubeUniquenessOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction NNReal
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
namespace PlanarArxiv.Construction
open RadialPower Matching MatchingGreen Geometric ProjectedLinear LinearInverse
  NonlinearFixedPoint ProjectionCell TransportCorrection ReducedEquations TubeUniqueness
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

def OriginalPolynomialIsolation {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (k₀ k₁ m η : ℝ) (ξstar : Fin N → E) : Prop :=
  ∃R ρ : ℝ, ∃χ : ℝ → ℝ, ∃H Cg P Ccorr Cforce cstar : ℝ,
    0 < R ∧ 0 < ρ ∧ 0 ≤ H ∧ 0 < Cg ∧ 0 < P ∧ 0 < Ccorr ∧ 0 < Cforce ∧ 0 < cstar ∧
    ∃A : (p : ℝ) → P ≤ p → ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ
      (closedBall ξstar R),
    ∀p (hp : P ≤ p),∃Ξ : Icc k₀ k₁ → closedBall ξstar R,
      Continuous Ξ ∧ ∀κ : Icc k₀ k₁,
      (A p hp).ambientForce κ (Ξ κ)=0 ∧
      let zstar := ((A p hp).a (κ,Ξ κ)).correctedClosedPair
      PositiveClassicalPair Ω p ((κ : ℝ)*p) zstar ∧
      ∀z : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),PositiveClassicalPair Ω p ((κ : ℝ)*p) z →
        ‖z.1-zstar.1‖+‖z.2-zstar.2‖ ≤ cstar/(2*p^2) → z=zstar

/-- The nondegenerate clause of Theorem 5.11 for the same actual family
and the same selected zero supplied by Corollary 5.5. The isolation ball
has the manuscript polynomial radius cstar/(2p²). -/
theorem original_polynomial_isolation_with_parameters {N : ℕ} [NeZero N] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x) (hconn : IsPreconnected Ω)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    {k₀ k₁ m l u σ η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hσ : 0 < σ) (hσ2 : σ ≤ 2)
    (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {ξstar : Fin N → E} (ha : ξstar∈admissibleConfigurations N Ω)
    (L : (Fin N → E)≃L[ℝ](Fin N → E))
    (hHess : HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit : canonicalInteractionGradient hΩ hb hg ξstar=0) :
    OriginalPolynomialIsolation hΩ hb hg k₀ k₁ m η ξstar := by
  classical
  obtain ⟨R,ρ,χ,H,Cg,P₀,Ccorr,Cforce,D,hR,hρ,hH,hCg,hP₀,hCc,hCf,hD,hK,hConv,hsub,
    hχinf,_hχb,hχone,hχcut,hχ01,hnear,hinside,hsep,A₀,_hopen,_hconv,_hstar,hA⟩ :=
    actual_original_unique_reduced_zero_with_parameters hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm
      hσ hσ2 hη hη1 hηm ha L hHess hcrit
  have hK₀sub : closedBall ξstar (R/2)⊆interior (closedBall ξstar R) := by
    rw [interior_closedBall ξstar hR.ne']
    exact closedBall_subset_ball (by linarith)
  obtain ⟨PR,cstar,_Cmove,_hPR,hcstar,_hCmove,hRigid⟩ := actual_family_polynomial_tube_rigidity
    (Ccorr:=Ccorr) (Cforce:=Cforce) hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg.le
    hK hConv hsub (isCompact_closedBall _ _) hK₀sub hinside hsep
    hσ hσ2 hη hη1 hηm hχinf hnear hχ01 hχcut
  obtain ⟨PM,_hPM,hMembership⟩ := chosen_family_constructed_tube_membership
    hconn hk₀ hk hρ hH hCg.le (by linarith : 2 < m) hη hCc hD.le hinside
    (hχinf.of_le (by norm_num)) hnear ξstar (ball ξstar (R/2))
    (isOpen_ball.mem_nhds (mem_ball_self (half_pos hR)))
  obtain ⟨PS,_hPS,hSmall⟩ := actual_concentration_contraction_threshold
    (M:=1) (D:=2*Ccorr/cstar) (C₀:=1) hk₀ hk hη (by norm_num) (by positivity) (by norm_num)
  let P := max P₀ (max PR (max PM PS))
  have hP : 0 < P := hP₀.trans_le (le_max_left _ _)
  let A : (p : ℝ) → P ≤ p → ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ
      (closedBall ξstar R) := fun p hp=>A₀ p ((le_max_left _ _).trans hp)
  refine ⟨R,ρ,χ,H,Cg,P,Ccorr,Cforce,cstar,hR,hρ,hH,hCg,hP,hCc,hCf,hcstar,A,?_⟩
  intro p hp
  have hp₀ : P₀ ≤ p := (le_max_left _ _).trans hp
  have hpR : PR ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpM : PM ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hpS : PS ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hp0 : 0 < p := hP.trans_le hp
  obtain ⟨Ξ,_U,_V,hΞ,_hΞv,_hUV,_hUVc,hSelected,_hContinuous⟩ := hA p hp₀
  refine ⟨Ξ,hΞ,?_⟩
  intro κ
  obtain ⟨hball,hzero,hunique,_hinverse,_hraw,hc,hrate,_hrate2⟩ := hSelected κ
  obtain ⟨hInner,hLit,hU2,hV2,hUC1,hVC1,hU0,hV0,hPos,hPDE,hResidual⟩ :=
    hMembership p hpM (A p hp) κ (Ξ κ) hc hrate
  refine ⟨hzero,⟨(fun x=>((A p hp).d (κ,Ξ κ)).sumU x+((A p hp).a (κ,Ξ κ)).φ x),
    (fun x=>((A p hp).d (κ,Ξ κ)).sumV x+((A p hp).a (κ,Ξ κ)).ψ x),
    hLit,hU2,hV2,hUC1.continuousOn,hVC1.continuousOn,hU0,hV0,hPos,hPDE⟩,?_⟩
  intro z hz hClose
  have hCorr : Ccorr*(Real.exp (-(p*concentrationRate κ)))^η ≤ cstar/(2*p^2) := by
    have hh := mul_le_mul_of_nonneg_left (hSmall p κ hpS κ.property).2.2 hcstar.le
    have he : cstar*((2*Ccorr/cstar)*p^2*(Real.exp (-(p*concentrationRate κ)))^η)=
        2*Ccorr*p^2*(Real.exp (-(p*concentrationRate κ)))^η := by field_simp [hcstar.ne']
    rw [he] at hh
    apply (le_div_iff₀ (by positivity : 0 < 2*p^2)).mpr
    nlinarith
  have hTube : ‖z.1-((A p hp).d (κ,Ξ κ)).closedU‖+
      ‖z.2-((A p hp).d (κ,Ξ κ)).closedV‖ ≤ cstar/p^2 := by
    have ht1 := norm_sub_le_norm_sub_add_norm_sub z.1
      ((A p hp).a (κ,Ξ κ)).correctedClosedPair.1 ((A p hp).d (κ,Ξ κ)).closedU
    have ht2 := norm_sub_le_norm_sub_add_norm_sub z.2
      ((A p hp).a (κ,Ξ κ)).correctedClosedPair.2 ((A p hp).d (κ,Ξ κ)).closedV
    have hhalf : cstar/(2*p^2)+cstar/(2*p^2)=cstar/p^2 := by ring
    have hh := hResidual.trans hCorr
    change ‖((A p hp).a (κ,Ξ κ)).correctedClosedPair.1-((A p hp).d (κ,Ξ κ)).closedU‖+
      ‖((A p hp).a (κ,Ξ κ)).correctedClosedPair.2-((A p hp).d (κ,Ξ κ)).closedV‖ ≤ cstar/(2*p^2) at hh
    nlinarith only [ht1,ht2,hClose,hh,hhalf]
  obtain ⟨U,V,haZ,hZU2,hZV2,hZUc,hZVc,hZU0,hZV0,hZpos,hZE⟩ := hz
  obtain ⟨ξ,hξ,_hmove,hEq,_hcz,hforce⟩ := hRigid p hpR (A p hp) κ (Ξ κ)
    (ball_subset_closedBall hInner) z U V haZ hZU2 hZV2 hZUc hZVc hZU0 hZV0 hZpos hZE hTube
  have hξball : (ξ : Fin N → E)∈ball ξstar R := by
    simpa only [interior_closedBall ξstar hR.ne'] using hξ
  obtain ⟨q,_hq,huniq⟩ := hunique
  have hξq := huniq ⟨ξ,hξball⟩ hforce
  have hΞq := huniq ⟨Ξ κ,hball⟩ hzero
  have hsame : ξ=Ξ κ := Subtype.ext
    (congrArg (fun x : ball ξstar R=>(x : Fin N → E)) (hξq.trans hΞq.symm))
  subst ξ
  exact hEq

theorem theorem_5_11_nondegenerate {N : ℕ} [NeZero N] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hconn : IsPreconnected Ω)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {ξstar : Fin N → E} (ha : ξstar∈admissibleConfigurations N Ω)
    (L : (Fin N → E)≃L[ℝ](Fin N → E))
    (hHess : HasFDerivAt (canonicalInteractionGradient hΩ hb
      (fun x hx=>(hholder x hx).to_C2)) L.toContinuousLinearMap ξstar)
    (hcrit : canonicalInteractionGradient hΩ hb (fun x hx=>(hholder x hx).to_C2) ξstar=0) :
    ∃m η : ℝ,2 < m ∧ 0 < η ∧ η < 1 ∧ OriginalPolynomialIsolation hΩ hb
      (fun x hx=>(hholder x hx).to_C2) k₀ k₁ m η ξstar := by
  obtain ⟨m,l,u,σ,η,hJ,hm0,hm,hσ,hσ2,hη,hη1,hηm⟩ := construction_parameter_selection hk₀ hk
  exact ⟨m,η,hm0,hη,hη1,original_polynomial_isolation_with_parameters hΩ hb
    (fun x hx=>(hholder x hx).to_C2) hconn hholder hα₀ hα₀1 hJ hk₀ hk hm hσ hσ2 hη hη1 hηm
    ha L hHess hcrit⟩

end PlanarArxiv.Construction
