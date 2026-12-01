import FirstCorrectionOriginalZeroFamily
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperFirstCorrectionActualZeroSelection
import PaperFirstCorrectionActualZeroAPI
import PaperUniqueReducedZeroNeighborhood
import UniqueReducedZeroTransportCutoff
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

/-- Original construction data internally produce one actual refined family,
its own selected centers, vanishing original multipliers and actual C1 solutions. -/
theorem original_refined_actual_zero_family {N:ℕ} [NeZero N] {Ω:Set E}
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
    ∃R ρ:ℝ,∃χ:ℝ→ℝ,∃H Cg P Ccorr C B b D:ℝ,
      0<R ∧ 0<ρ ∧ 0≤H ∧ 0<Cg ∧ 0<P ∧ 0<Ccorr ∧ 0<C ∧ 0<B ∧ 0<b ∧ 0<D ∧
      IsCompact (closedBall ξstar R) ∧ Convex ℝ (closedBall ξstar R) ∧
      ξstar∈interior (closedBall ξstar R) ∧ closedBall ξstar R⊆admissibleConfigurations N Ω ∧
      ContDiff ℝ ∞ χ ∧ (∀s,|χ s|≤1) ∧
      (∀s,0 ≤ s → s ≤ ρ → χ s=1) ∧ (∀s,2*ρ ≤ s → χ s=0) ∧
      (∀s,χ s∈Icc (0:ℝ) 1) ∧ (∀ᶠs in 𝓝 (0:ℝ),χ s=1) ∧
      (∀ξ∈closedBall ξstar R,∀i,ball (ξ i) (4*ρ)⊆Ω) ∧
      (∀ξ∈closedBall ξstar R,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
      ∃A:(p:ℝ)→P≤p→ActualRefinedForceFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C B b p χ
          (closedBall ξstar R),
      ∃Ξ:(p:ℝ)→P≤p→Icc k₀ k₁→closedBall ξstar R,
        ∀p(hp:P≤p),∀κ:Icc k₀ k₁,
          let ξ:Fin N→E:=Ξ p hp κ
          let U:=fun x=>((A p hp).d (κ,Ξ p hp κ)).sumU x+((A p hp).a (κ,Ξ p hp κ)).φ x
          let V:=fun x=>((A p hp).d (κ,Ξ p hp κ)).sumV x+((A p hp).a (κ,Ξ p hp κ)).ψ x
          (A p hp).F κ ξ=0 ∧
          ‖ξ-ξstar‖≤D/p ∧ ‖WithLp.toLp 2 ξ-WithLp.toLp 2 ξstar‖≤D/p ∧
          (∀i:Fin N,nonlinearForce p ((κ:ℝ)*p) U V (ξ i) (3*ρ)=0) ∧
          (∀j:Fin N×Fin 2,((A p hp).a (κ,Ξ p hp κ)).c j=0) ∧
          ContDiffOn ℝ 1 U (closure Ω) ∧ ContDiffOn ℝ 1 V (closure Ω) := by
  classical
  obtain ⟨R,δ,hR,_hδ,hK,hConv,hint,hsub,_hbudget⟩:=
    actual_nondegenerate_compact_neighborhood hΩ hb hg hholder hα₀ hα₀1 ha L hHess
  let K:=closedBall ξstar R
  obtain ⟨ρ,hρ,hinside,hsep,χ,hχinf,hχ2,_hχcompact,hχ01,hχb,hχone,hnear,hχcut,_hχ3⟩:=
    compact_configuration_original_cutoff hΩ hK hsub
  obtain ⟨ζ,hζ,hζabs,hone,hcut⟩:=exists_unique_zero_transport_cutoff hρ
  obtain ⟨H,Cg,P₀,Ccorr,C,B,b,hH,hCg,hP₀,hCc,hC,hB,hbpos,hA⟩:=
    actual_refined_force_family_exists hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hK hinside hsep
      hσ hσ2 hη hη1 hηm hχb hχ2 hnear hχone hχcut hζ hζabs hone hcut
  let A₀:(p:ℝ)→P₀≤p→ActualRefinedForceFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C B b p χ K:=
    fun p hp=>Classical.choice (hA p hp)
  obtain ⟨P₁,D,hPP₀,hP₁,hD,Ξ,hΞ⟩:=actual_refined_family_zero_selection
    hΩ hb hg hholder hα₀ hα₀1 hK hsub hk₀ hP₀ hC A₀ hint L hHess hcrit
  obtain ⟨PZ,_hPZ,hZero⟩:=actual_refined_zero_multipliers
    (C:=C) (B:=B) hk₀ hk hH hρ hCg.le (by linarith : 2 < m) hη hCc.le hbpos
    (hχinf.of_le (by norm_num)) hnear hχ01 hχcut hinside hsep
  let P:=max P₁ PZ
  have hPP₁:P₁≤P:=le_max_left _ _
  have hPPZ:PZ≤P:=le_max_right _ _
  let A:(p:ℝ)→P≤p→ActualRefinedForceFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C B b p χ K:=
    fun p hp=>A₀ p (hPP₀.trans (hPP₁.trans hp))
  let Ξfinal:(p:ℝ)→P≤p→Icc k₀ k₁→K:=fun p hp κ=>Ξ p (hPP₁.trans hp) κ
  refine ⟨R,ρ,χ,H,Cg,P,Ccorr,C,B,b,D,hR,hρ,hH,hCg,hP₁.trans_le hPP₁,hCc,hC,hB,hbpos,hD,
    hK,hConv,hint,hsub,hχinf,hχb,hχone,hχcut,hχ01,hnear,hinside,hsep,A,Ξfinal,?_⟩
  intro p hp κ
  have hh:=hΞ p (hPP₁.trans hp) κ
  refine ⟨hh.1,hh.2.1,hh.2.2,?_,?_,?_,?_⟩
  · exact fun i=>actual_refined_zero_raw (A p hp) hbpos κ (Ξfinal p hp κ) hh.1 i
  · exact hZero p (hPPZ.trans hp) (A p hp) κ (Ξfinal p hp κ) hh.1
  · exact ((A p hp).a (κ,Ξfinal p hp κ)).correctedU_C1
  · exact ((A p hp).a (κ,Ξfinal p hp κ)).correctedV_C1

end PlanarArxiv.Construction
