import PaperMorseForceGramFactor
import PaperCorrectionActualFamilyCoefficients

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary RadialPower RadialPower.ProjectedLinear RadialPower.ReducedEquations
open RadialPower.Matching RadialPower.Geometric RadialPower.ProjectionCell
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_family_force_gram_continuous {N:ℕ} {Ω:Set E} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x) {k₀ k₁ ρ H Cg m η M C l u:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁) (hH:0≤H)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    {χ:ℝ→ℝ} (hχ:ContDiff ℝ 1 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1):
    ∃P>0,∀p≥P,∀A:ActualC1ReducedFamily ho hb hg k₀ k₁ ρ H Cg m η M C p χ K,
      ∀κ:Icc k₀ k₁,∀ξ:K,(ξ:Fin N→E)∈interior K→∀i l j,
        ContinuousAt (fun y:K=>familyForceGram A (κ,y) hχ.continuous i l j) ξ:=by
  obtain ⟨G,_,hG⟩:=exists_compact_dirichlet_operator_graph ho hb hg
  obtain ⟨P,hP,hdata⟩:=actual_family_coefficients_contDiffOn ho hb hg hJ hk₀ hk hH hK hsub hχ hnear G hG
  refine ⟨P,hP,?_⟩
  intro p hp A κ ξ hξ i l j
  obtain ⟨_,Q,_,_,_,hQ,_,_,_,he⟩:=hdata p hp A.d A.hdp A.hdk A.hdx (fun t=>(A.htube t).le) κ
  have heq (y:K):Q y (i,l)=familyTestWeight A (κ,y) hχ.continuous (i,l):=by
    ext x
    exact (he y).2.1 _ x
  have hQ₀:ContinuousAt (fun y:K=>Q y (i,l)) ξ:=by
    have h₀:=((hQ ξ hξ).contDiffAt (isOpen_interior.mem_nhds hξ)).continuousAt
    exact (continuous_apply (i,l)).continuousAt.comp (h₀.comp continuous_subtype_val.continuousAt)
  have hw:ContinuousAt (fun y:K=>familyTestWeight A (κ,y) hχ.continuous (i,l)) ξ:=by
    simpa only [heq] using hQ₀
  have hD:ContinuousAt (fun y:K=>familySpatialDirection A (κ,y) (EuclideanSpace.single j 1)) ξ:=
    (familySpatialDirection_continuous A _).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  exact ((closedWeightedIntegralCLM ho hb).continuous.continuousAt.comp hw).clm_apply hD

end PlanarArxiv.Construction
