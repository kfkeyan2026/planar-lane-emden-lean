import TubeUniquenessOriginalStatement
import PolynomialUniquenessActualRigidity
import PolynomialUniquenessHalfBall

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.TubeUniqueness
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionCell TransportCorrection ReducedEquations TubeModulation
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original polynomial neighborhood of an actual matching background,
using the manuscript sum of component supremum norms. -/
def InActualPolynomialTube {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η Ccorr Cforce p : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    (A : ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ K)
    (κ : Icc k₀ k₁) (O₀ : Set (Fin N → E)) (cstar : ℝ)
    (z : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) : Prop :=
  ∃ξ₀ : K,(ξ₀ : Fin N → E)∈O₀ ∧
    ‖z.1-(A.d (κ,ξ₀)).closedU‖+‖z.2-(A.d (κ,ξ₀)).closedV‖ ≤
      cstar/p^2

/-- Both the uniform background neighborhood and the half-radius ball
around the very same constructed solution have actual uniqueness. -/
def OriginalPolynomialUniquenessSupply {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (k₀ k₁ m η : ℝ) (ξstar : Fin N → E) : Prop :=
  ∃R ρ : ℝ,∃χ : ℝ → ℝ,∃H Cg P₀ Ccorr Cforce : ℝ,
    0 < R ∧ 0 < ρ ∧ 0 ≤ H ∧ 0 < Cg ∧ 0 < P₀ ∧ 0 < Ccorr ∧ 0 < Cforce ∧
    IsCompact (closedBall ξstar R) ∧ Convex ℝ (closedBall ξstar R) ∧
    closedBall ξstar R⊆admissibleConfigurations N Ω ∧
    ContDiff ℝ ∞ χ ∧ (∀s,χ s∈Icc (0 : ℝ) 1) ∧
    (∀s,0 ≤ s → s ≤ ρ → χ s=1) ∧ (∀s,2*ρ ≤ s → χ s=0) ∧
    (∀ξ∈closedBall ξstar R,∀i,ball (ξ i) (4*ρ)⊆Ω) ∧
    (∀ξ∈closedBall ξstar R,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
    ∃A : (p : ℝ) → P₀ ≤ p → ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg
      m η Ccorr Cforce p χ (closedBall ξstar R),
    ∃Ξ : (p : ℝ) → P₀ ≤ p → Icc k₀ k₁ → closedBall ξstar R,
      (∀p hp,Continuous (Ξ p hp)) ∧
      (∀p hp κ,((Ξ p hp κ) : Fin N → E)∈ball ξstar R ∧
        (A p hp).ambientForce κ (Ξ p hp κ)=0 ∧
        (∃!ξ : ball ξstar R,(A p hp).ambientForce κ ξ=0)) ∧
      ∀O₀ : Set (Fin N → E),O₀∈𝓝 ξstar → IsCompact (closure O₀) →
      closure O₀⊆ball ξstar R →
      ∃P cstar : ℝ,P₀ ≤ P ∧ 0 < P ∧ 0 < cstar ∧ ∀p (hp₀ : P₀ ≤ p),P ≤ p → ∀κ : Icc k₀ k₁,
        let t := (κ,Ξ p hp₀ κ)
        let zstar := (((A p hp₀).d t).closedU,((A p hp₀).d t).closedV)+((A p hp₀).a t).closedPair
        ((Ξ p hp₀ κ) : Fin N → E)∈O₀ ∧
        PositiveClassicalPair Ω p ((κ : ℝ)*p) zstar ∧
        InActualPolynomialTube (A p hp₀) κ O₀ cstar zstar ∧
        (∀z,PositiveClassicalPair Ω p ((κ : ℝ)*p) z →
          InActualPolynomialTube (A p hp₀) κ O₀ cstar z → z=zstar) ∧
        ∀z,PositiveClassicalPair Ω p ((κ : ℝ)*p) z →
          ‖z.1-zstar.1‖+‖z.2-zstar.2‖ ≤ cstar/(2*p^2) → z=zstar

/-- Same-family polynomial uniqueness with matching parameters transparent.
All analytic bounds, modulation, polynomial bootstrap and selected positive
solution membership are supplied internally. -/
theorem original_polynomial_uniqueness_with_parameters {N : ℕ} [NeZero N] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x) (hconn : IsPreconnected Ω)
    {k₀ k₁ m l u σ η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hσ : 0 < σ) (hσ2 : σ ≤ 2)
    (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {ξstar : Fin N → E} (ha : ξstar∈admissibleConfigurations N Ω)
    (L : (Fin N → E)≃L[ℝ](Fin N → E))
    (hHess : HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit : canonicalInteractionGradient hΩ hb hg ξstar=0) :
    OriginalPolynomialUniquenessSupply hΩ hb hg k₀ k₁ m η ξstar := by
  classical
  obtain ⟨R,ρ,χ,H,Cg,P₀,Ccorr,Cforce,D,hR,hρ,hH,hCg,hP₀,hCc,hCf,hD,hK,hConv,hsub,
    hχinf,_hχb,hχone,hχcut,hχ01,hnear,hinside,hsep,A,_hopen,_hballconv,_hstar,hA⟩ :=
    actual_original_unique_reduced_zero_with_parameters hΩ hb hg hJ hk₀ hk hm hσ hσ2
      hη hη1 hηm ha L hHess hcrit
  choose Ξ Us Vs hΞ _hΞv _hUV _hUVc hChosen _hContinuity using hA
  refine ⟨R,ρ,χ,H,Cg,P₀,Ccorr,Cforce,hR,hρ,hH,hCg,hP₀,hCc,hCf,hK,hConv,hsub,
    hχinf,hχ01,hχone,hχcut,hinside,hsep,A,Ξ,hΞ,?_,?_⟩
  · intro p hp κ
    exact ⟨(hChosen p hp κ).1,(hChosen p hp κ).2.1,(hChosen p hp κ).2.2.1⟩
  · intro O₀ hO₀ hK₀ hK₀ball
    have hK₀int : closure O₀⊆interior (closedBall ξstar R) := by
      simpa only [interior_closedBall ξstar hR.ne'] using hK₀ball
    obtain ⟨PR,cstar,_hPR,hcstar,hRigidity⟩ := actual_family_polynomial_tube_rigidity hΩ hb hg hJ hk₀ hk hm hρ hH
      hCg.le hK hConv hsub hK₀ hK₀int hinside hsep hσ hσ2 hη hη1 hηm hχinf hnear hχ01 hχcut
    obtain ⟨PC,_hPC,hMembership⟩ := chosen_family_constructed_tube_membership hconn hk₀ hk
      hρ hH hCg.le (by linarith : 2 < m) hη hCc hD.le hinside
      (hχinf.of_le (by simp)) hnear ξstar O₀ hO₀
    obtain ⟨PH,_hPH,hHalf⟩ := exponential_error_below_half_polynomial hk₀ hk hη hCc.le hcstar
    refine ⟨max P₀ (max PR (max PC PH)),cstar,le_max_left _ _,
      hP₀.trans_le (le_max_left _ _),hcstar,?_⟩
    intro p hp₀ hp κ t zstar
    have hpR : PR ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
    have hpC : PC ≤ p := (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
    have hpH : PH ≤ p := (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
    obtain ⟨hball,hzero,hunique,_hinverse,_hraw,hc,hrate,_hrate2⟩ := hChosen p hp₀ κ
    obtain ⟨hO,hliteral,hU2,hV2,hUC1,hVC1,hU0,hV0,hpos,hPDE,hsmall⟩ :=
      hMembership p hpC (A p hp₀) κ (Ξ p hp₀ κ) hc hrate
    have hSelectedPositive : PositiveClassicalPair Ω p ((κ : ℝ)*p) zstar :=
      ⟨_,_,hliteral,hU2,hV2,hUC1.continuousOn,hVC1.continuousOn,hU0,hV0,hpos,hPDE⟩
    have hNearHalf : ‖zstar.1-((A p hp₀).d t).closedU‖+
        ‖zstar.2-((A p hp₀).d t).closedV‖ ≤ cstar/(2*p^2) :=
      hsmall.trans (hHalf p κ hpH κ.property)
    have hUnique : ∀z,PositiveClassicalPair Ω p ((κ : ℝ)*p) z →
        InActualPolynomialTube (A p hp₀) κ O₀ cstar z → z=zstar := by
      intro z hz hTube
      obtain ⟨U,V,hzLiteral,hzU2,hzV2,hzUc,hzVc,hzU0,hzV0,hzpos,hzPDE⟩ := hz
      obtain ⟨ξ₀,hξ₀,hzsmall⟩ := hTube
      obtain ⟨ξ,hξ,hzEq,_hcz,hforce⟩ := hRigidity p hpR (A p hp₀) κ ξ₀
        (subset_closure hξ₀) z U V hzLiteral hzU2 hzV2 hzUc hzVc hzU0 hzV0 hzpos hzPDE hzsmall
      have hξball : (ξ : Fin N → E)∈ball ξstar R := by
        simpa only [interior_closedBall ξstar hR.ne'] using hξ
      obtain ⟨q,_hq,hqunique⟩ := hunique
      have hxq : (⟨(ξ : Fin N → E),hξball⟩ : ball ξstar R)=q :=
        hqunique ⟨(ξ : Fin N → E),hξball⟩ hforce
      have hstarq : (⟨(Ξ p hp₀ κ : Fin N → E),hball⟩ : ball ξstar R)=q :=
        hqunique ⟨(Ξ p hp₀ κ : Fin N → E),hball⟩ hzero
      have heqBall : (⟨ξ,hξball⟩ : ball ξstar R)=⟨Ξ p hp₀ κ,hball⟩ :=
        hxq.trans hstarq.symm
      have heq : ξ=Ξ p hp₀ κ := Subtype.ext
        (congrArg (fun b : ball ξstar R => (b : Fin N → E)) heqBall)
      subst ξ
      exact hzEq
    refine ⟨hO,hSelectedPositive,?_,hUnique,?_⟩
    · refine ⟨Ξ p hp₀ κ,hO,hNearHalf.trans ?_⟩
      have hhalf : 0 ≤ cstar/(2*p^2) := div_nonneg hcstar.le (by positivity)
      have heq : cstar/(2*p^2)+cstar/(2*p^2)=cstar/p^2 := by ring
      linarith
    · intro z hz hNear
      apply hUnique z hz
      refine ⟨Ξ p hp₀ κ,hO,?_⟩
      exact pair_half_polynomial_ball_containment z zstar
        (((A p hp₀).d t).closedU,((A p hp₀).d t).closedV) hNear hNearHalf

/-- The original polynomial uniqueness corollary, including its half-radius
ball around the constructed pair, with all auxiliary parameters internal. -/
theorem original_polynomial_uniqueness {N : ℕ} [NeZero N] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x) (hconn : IsPreconnected Ω)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {ξstar : Fin N → E} (ha : ξstar∈admissibleConfigurations N Ω)
    (L : (Fin N → E)≃L[ℝ](Fin N → E))
    (hHess : HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit : canonicalInteractionGradient hΩ hb hg ξstar=0) :
    ∃m η : ℝ,2 < m ∧ 0 < η ∧ η < 1 ∧
      OriginalPolynomialUniquenessSupply hΩ hb hg k₀ k₁ m η ξstar := by
  obtain ⟨m,l,u,σ,η,hJ,hm0,hm,hσ,hσ2,hη,hη1,hηm⟩ := construction_parameter_selection hk₀ hk
  exact ⟨m,η,hm0,hη,hη1,original_polynomial_uniqueness_with_parameters hΩ hb hg hconn hJ hk₀ hk hm
    hσ hσ2 hη hη1 hηm ha L hHess hcrit⟩

end RadialPower.TubeUniqueness
