import FirstCorrectionActualZeroSelection
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperFirstCorrectionActualFamily
import PaperFirstCorrectionForceC0Rate
import FirstCorrectionChosenExistence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen ReducedC1 ReducedEquations
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Select zeros of the supplied actual refined family itself. Its genuine
remainder estimate supplies the O(1/p) perturbation bound, and its genuine
ambient C1 regularity supplies fiberwise continuity. No zero, approximate
zero, or force approximation is an additional hypothesis. -/
theorem actual_refined_family_zero_selection {N : ℕ} [NeZero N] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ ρ H₀ Cg m η Ccorr C B b P₀ : ℝ} {χ : ℝ→ℝ}
    {K : Set (Fin N→E)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations N Ω)
    (hk₀ : 0 < k₀) (hP₀ : 0 < P₀) (hC : 0 < C)
    (A : (p:ℝ)→P₀≤p→ActualRefinedForceFamily hΩ hb hg
      k₀ k₁ ρ H₀ Cg m η Ccorr C B b p χ K)
    {ξstar : Fin N→E} (hstar : ξstar∈interior K)
    (L : (Fin N→E)≃L[ℝ](Fin N→E))
    (hHess : HasFDerivAt (canonicalInteractionGradient hΩ hb hg)
      L.toContinuousLinearMap ξstar)
    (hcrit : canonicalInteractionGradient hΩ hb hg ξstar=0) :
    ∃(P Cnear:ℝ)(hPP₀:P₀≤P),0 < P ∧ 0 < Cnear ∧
      ∃Ξ:(p:ℝ)→P≤p→Icc k₀ k₁→K,
      ∀p (hp:P≤p) (κ:Icc k₀ k₁),
        (A p (hPP₀.trans hp)).F κ (Ξ p hp κ)=0 ∧
        ‖((Ξ p hp κ:K):Fin N→E)-ξstar‖ ≤ Cnear/p ∧
        ‖WithLp.toLp 2 ((Ξ p hp κ:K):Fin N→E)-WithLp.toLp 2 ξstar‖ ≤ Cnear/p := by
  classical
  obtain ⟨D,hD,hRate⟩ := refined_configuration_expansion_C0_rate hΩ hb hg hholder hα₀ hα₀1 hK hsub hk₀ hC
  let F := fun p (hp:P₀≤p) (t:Icc k₀ k₁×K)=>(A p hp).F t.1 t.2
  have hFamily : ∀p hp,∀κ:Icc k₀ k₁,
      Continuous (fun ξ:K=>F p hp (κ,ξ)) ∧
      ∀ξ:K,∀i:Fin N,‖F p hp (κ,ξ) i-canonicalInteractionGradient hΩ hb hg ξ i‖ ≤ D/p := by
    intro p hp κ
    constructor
    · change Continuous (fun ξ:K=>(A p hp).F κ ξ)
      exact continuousOn_iff_continuous_domRestrict.mp
        (fun ξ hξ=>((A p hp).force_C1 κ ξ hξ).continuousAt.continuousWithinAt)
    · intro ξ i
      have hh := hRate p κ ((A p hp).hp κ) κ.property.1 ((A p hp).F κ)
        ((A p hp).remainder_C1 κ) ((A p hp).remainder_bound κ) ξ ξ.property
      have hp0:0<p:=zero_lt_one.trans ((A p hp).hp κ)
      have ht := (pi_norm_le_iff_of_nonneg (div_nonneg hD.le hp0.le)).mp hh i
      simpa only [F,Pi.sub_apply] using ht
  obtain ⟨P,Cnear,hPP₀,hP,hCnear,hzero⟩ := chosen_first_order_family_zero_existence
    hP₀ hD F (canonicalInteractionGradient hΩ hb hg) hFamily hstar L hHess hcrit
  choose Ξ hΞ using hzero
  exact ⟨P,Cnear,hPP₀,hP,hCnear,Ξ,hΞ⟩

end PlanarArxiv.Construction



