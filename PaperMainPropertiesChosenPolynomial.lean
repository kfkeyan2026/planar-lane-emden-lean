import MainPropertiesChosenPolynomial
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperTubeUniquenessActualRigidity
import PaperTubeUniquenessConstructedMembership
import PolynomialUniquenessHalfBall

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionCell ProjectionWeak ReducedEquations TubeModulation TubeUniqueness
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original polynomial tube in the sum of the component suprema,
for the same actual family on the original C2 domain. -/
def InActualPolynomialTube {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η Ccorr Cforce p : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    (A : ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ K)
    (κ : Icc k₀ k₁) (O₀ : Set (Fin N → E)) (cstar : ℝ)
    (z : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) : Prop :=
  ∃ξ₀ : K,(ξ₀ : Fin N → E)∈O₀ ∧
    ‖z.1-(A.d (κ,ξ₀)).closedU‖+‖z.2-(A.d (κ,ξ₀)).closedV‖ ≤ cstar/p^2

/-- Polynomial tube and centered half-ball uniqueness for any already chosen
actual family and its own selected zero. Only the established reduced zero
uniqueness and center estimate enter; no solution family is reselected. -/
theorem main_properties_chosen_polynomial {N:ℕ} [NeZero N] {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) (hconn:IsPreconnected Ω)
    {k₀ k₁ m l u σ η ρ H Cg Ccorr Cforce D:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2 + σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCc:0<Ccorr) (hD:0≤D)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hConv:Convex ℝ K)
    (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0<σ) (hσ2:σ≤2) (hη:0<η) (hη1:η<1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχ:ContDiff ℝ ∞ χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχ01:∀s,χ s∈Icc (0:ℝ) 1) (hχcut:∀s,2*ρ ≤ s →χ s=0)
    (ξstar:Fin N→E) (O₀:Set (Fin N→E)) (hO₀:O₀∈𝓝 ξstar)
    (hK₀:IsCompact (closure O₀)) (hK₀sub:closure O₀⊆interior K) :
    ∃P cstar:ℝ,0<P ∧0<cstar ∧∀p≥P,
      ∀A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ K,
      ∀κ:Icc k₀ k₁,∀ξ:K,
      (A.a (κ,ξ)).c=0 → ‖(ξ:Fin N→E)-ξstar‖≤D*Real.log p/p →
      (∀y:K,(y:Fin N→E)∈interior K→A.ambientForce κ y=0→y=ξ) →
      let zstar:=((A.d (κ,ξ)).closedU,(A.d (κ,ξ)).closedV)+(A.a (κ,ξ)).closedPair
      (ξ:Fin N→E)∈O₀ ∧ PositiveClassicalPair Ω p ((κ:ℝ)*p) zstar ∧
      InActualPolynomialTube A κ O₀ cstar zstar ∧
      (∀z,PositiveClassicalPair Ω p ((κ:ℝ)*p) z→
        InActualPolynomialTube A κ O₀ cstar z→z=zstar) ∧
      (∀z,PositiveClassicalPair Ω p ((κ:ℝ)*p) z→
        ‖z.1-zstar.1‖+‖z.2-zstar.2‖≤cstar/(2*p^2)→z=zstar) := by
  obtain ⟨PR,cstar,_Cmove,hPR,hcstar,_hMove,hRigidity⟩:=actual_family_polynomial_tube_rigidity (Cforce:=Cforce)
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hK hConv hsub hK₀ hK₀sub
    hinside hsep hσ hσ2 hη hη1 hηm hχ hnear hχ01 hχcut
  obtain ⟨PC,_hPC,hMembership⟩:=chosen_family_constructed_tube_membership (Cforce:=Cforce)
    hconn hk₀ hk hρ hH hCg (by linarith : 2 < m) hη hCc hD hinside
    (hχ.of_le (by simp)) hnear ξstar O₀ hO₀
  obtain ⟨PH,_hPH,hHalf⟩:=exponential_error_below_half_polynomial hk₀ hk hη hCc.le hcstar
  refine ⟨max PR (max PC PH),cstar,hPR.trans_le (le_max_left _ _),hcstar,?_⟩
  intro p hp A κ ξ hc hrate hunique zstar
  have hpR:PR≤p:=(le_max_left _ _).trans hp
  have hpC:PC≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpH:PH≤p:=(le_max_right _ _).trans ((le_max_right _ _).trans hp)
  obtain ⟨hO,hliteral,hU2,hV2,hUC1,hVC1,hU0,hV0,hpos,hPDE,hsmall⟩:=
    hMembership p hpC A κ ξ (fun j=>congrFun hc j) hrate
  have hpositive:PositiveClassicalPair Ω p ((κ:ℝ)*p) zstar:=
    ⟨_,_,hliteral,hU2,hV2,hUC1.continuousOn,hVC1.continuousOn,hU0,hV0,hpos,hPDE⟩
  have hNearHalf:‖zstar.1-(A.d (κ,ξ)).closedU‖+‖zstar.2-(A.d (κ,ξ)).closedV‖≤cstar/(2*p^2):=
    hsmall.trans (hHalf p κ hpH κ.property)
  have hUnique:∀z,PositiveClassicalPair Ω p ((κ:ℝ)*p) z→
      InActualPolynomialTube A κ O₀ cstar z→z=zstar:=by
    intro z hz hTube
    obtain ⟨U,V,hzLiteral,hzU2,hzV2,hzUc,hzVc,hzU0,hzV0,hzpos,hzPDE⟩:=hz
    obtain ⟨ξ₀,hξ₀,hzsmall⟩:=hTube
    obtain ⟨y,hy,_hmove,hzEq,_hcy,hforce⟩:=hRigidity p hpR A κ ξ₀
      (subset_closure hξ₀) z U V hzLiteral hzU2 hzV2 hzUc hzVc hzU0 hzV0 hzpos hzPDE hzsmall
    have hyξ:y=ξ:=hunique y hy hforce
    subst y
    exact hzEq
  refine ⟨hO,hpositive,?_,hUnique,?_⟩
  · refine ⟨ξ,hO,hNearHalf.trans ?_⟩
    have hhalf:0≤cstar/(2*p^2):=div_nonneg hcstar.le (by positivity)
    have heq:cstar/(2*p^2)+cstar/(2*p^2)=cstar/p^2:=by ring
    linarith
  · intro z hz hNear
    apply hUnique z hz
    exact ⟨ξ,hO,pair_half_polynomial_ball_containment z zstar
      ((A.d (κ,ξ)).closedU,(A.d (κ,ξ)).closedV) hNear hNearHalf⟩

end PlanarArxiv.Construction
