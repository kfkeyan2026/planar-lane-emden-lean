import MainPropertiesChosenNondegenerate
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperConstructedNondegenerateActualConclusion
import PaperConstructedNondegenerateChosenFamily

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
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

/-- Every given genuine family has the full original positive classical
nondegeneracy conclusion at its own zero. The compact Dirichlet operator
and the same-family tangent data are constructed internally. -/
theorem main_properties_chosen_nondegenerate {N:ℕ} [NeZero N] {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) (hconn:IsPreconnected Ω)
    {k₀ k₁ m l u ρ H Cg σ η Ccorr C:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCc:0 < Ccorr)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχ01:∀s,χ s∈Icc (0:ℝ) 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχone:∀s,0 ≤ s→s ≤ ρ→χ s=1) (hχcut:∀s,2*ρ ≤ s→χ s=0) :
    ∃P:ℝ,0<P ∧∀p≥P,
      ∀A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K,
      ∀κ:Icc k₀ k₁,∀ξ:K,(ξ:Fin N→E)∈interior K → (A.a (κ,ξ)).c=0 →
      Function.Injective (fderiv ℝ (A.ambientForce κ) ξ) →
      let U:=fun x=>(A.d (κ,ξ)).sumU x+(A.a (κ,ξ)).φ x
      let V:=fun x=>(A.d (κ,ξ)).sumV x+(A.a (κ,ξ)).ψ x
      ContDiffOn ℝ 2 U Ω ∧ ContDiffOn ℝ 2 V Ω ∧
      ContDiffOn ℝ 1 U (closure Ω) ∧ ContDiffOn ℝ 1 V (closure Ω) ∧
      EqOn U (fun _=>0) (frontier Ω) ∧ EqOn V (fun _=>0) (frontier Ω) ∧
      (∀x∈Ω,0<U x ∧0<V x) ∧
      (∀x∈Ω,-Laplacian.laplacian U x=(V x)^p ∧
        -Laplacian.laplacian V x=(U x)^((κ:ℝ)*p)) ∧
      OriginalDirichletNondegenerate Ω p ((κ:ℝ)*p) U V := by
  obtain ⟨G,hGc,hG⟩:=exists_compact_dirichlet_operator_graph hΩ hb hg
  have hχb:∀s,|χ s|≤1:=fun s=>by rw [abs_of_nonneg (hχ01 s).1];exact (hχ01 s).2
  obtain ⟨PD,hPD,hData⟩:=chosen_reduced_family_nondegenerate_data (C:=C)
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCc hK hsub hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ hnear hχone (fun s hs=>hχcut s (by linarith)) G hG
  obtain ⟨PN,_hPN,hNondeg⟩:=actual_family_full_nondegeneracy (C:=C)
    hΩ hb hg hholder hα₀ hα₀1 hconn hJ hk₀ hk hm hρ hH hCg hCc hK hsub hinside hsep hσ hσ2 hη hη1 hηm
    hχ01 hχ hnear hχone hχcut
  obtain ⟨PP,_hPP,hPos⟩:=chosen_C1_family_zero_multiplier_positive (m:=m) (C:=C)
    hconn hk₀ hk hρ hH hCg (by linarith) hη hCc hinside (hχ.of_le (by norm_num)) hnear
  refine ⟨max PD (max PN PP),hPD.trans_le (le_max_left _ _),?_⟩
  intro p hp A κ ξ hξ hc hinj U V
  have hpD:PD≤p:=(le_max_left _ _).trans hp
  have hpN:PN≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpP:PP≤p:=(le_max_right _ _).trans ((le_max_right _ _).trans hp)
  obtain ⟨B⟩:=hData p hpD A
  obtain ⟨hnd,hpos,hpde⟩:=hNondeg p hpN A G hGc hG B κ ξ hξ hc hinj
  obtain ⟨hU2,hV2,_hp,_hn,hU0,hV0,_hpu,_hpv,_hpe⟩:=
    hPos p hpP A (κ,ξ) (fun j=>congrFun hc j)
  exact ⟨hU2,hV2,(A.a (κ,ξ)).correctedU_C1,(A.a (κ,ξ)).correctedV_C1,
    hU0,hV0,hpos,hpde,hnd⟩

end PlanarArxiv.Construction
