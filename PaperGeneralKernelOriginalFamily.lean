import PaperActualGeneralKernel
import LinearOriginalRadialCutoff
import CorrectionConfigurationThickening
import PaperUniqueReducedZeroOriginalFamily
import PaperActualReducedKernelEquiv
import ConstructedNondegenerateMatrix
import ConstructedNondegenerateActualConclusion
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperContinuousDirichletRegularity
import PaperConstructedNondegenerateActualMomentEquiv
import PaperConstructedNondegenerateMultiplierDerivative
import PaperConstructedNondegenerateActualKernel
import PaperConstructedNondegeneratePositiveSolution
import PaperConstructedNondegenerateConclusion
import UniqueReducedZeroTransportCutoff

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
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ReducedC1 ReducedEquations
  ConstructedNondegenerate Nondegenerate
local notation "E" => EuclideanSpace ℝ (Fin 2)


def ActualGeneralKernelAt {N:ℕ} {Ω:Set E} [CompactSpace (closure Ω)]
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω} {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η Ccorr C p:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K)
    (G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ)) {hχ:ContDiff ℝ 2 χ}
    (B:NondegenerateActualFamily A G hχ) (κ:Icc k₀ k₁) (ξ:K) : Prop :=
  A.ambientForce κ ξ=0 →
    let L:=ContinuousLinearMap.id ℝ ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) -
      bcfDirichletCompactPart (A.d (κ,ξ)).p ((A.d (κ,ξ)).κ*(A.d (κ,ξ)).p)
        (A.d (κ,ξ)).hp (A.d (κ,ξ)).hq G (B.T κ ξ).1
    ∃e:LinearMap.ker (fderiv ℝ (A.ambientForce κ) ξ).toLinearMap ≃L[ℝ]
        LinearMap.ker L.toLinearMap,
      ∀v,(e v : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))=
        (fderiv ℝ (B.T κ) ξ (v : Fin N→E)).1

/-- Construct a single genuine ambient family on a compact neighborhood
of the whole original compact set. All original points are interior points
of that same family; no derivatives of arbitrary extensions are identified. -/
theorem original_general_kernel_family_with_parameters {N:ℕ} {Ω:Set E} [CompactSpace (closure Ω)]
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀:0<α₀) (hα₀1:α₀<1)
    {k₀ k₁ m l u σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2+σ < m) (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω) :
    ∃Kplus:Set (Fin N→E),IsCompact Kplus ∧ K⊆interior Kplus ∧
      Kplus⊆admissibleConfigurations N Ω ∧
    ∃ρ H Cg P Ccorr C:ℝ,∃χ:ℝ→ℝ,
      0<ρ ∧0≤H ∧0<Cg ∧0<P ∧0<Ccorr ∧0<C ∧
      (∀ξ∈Kplus,∀i,ball (ξ i) (4*ρ)⊆Ω) ∧
      (∀ξ∈Kplus,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
      ContDiff ℝ ∞ χ ∧ (∀s,χ s∈Icc (0:ℝ) 1) ∧
      (∀ᶠs in 𝓝 (0:ℝ),χ s=1) ∧
      (∀s,0 ≤ s → s ≤ ρ → χ s=1) ∧ (∀s,2*ρ ≤ s → χ s=0) ∧
    ∃hχ:ContDiff ℝ 2 χ,∃G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ),
      IsCompactOperator G ∧ ClosedDirichletGraph G ∧
      ∀p≥P,∃A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ Kplus,
        ∃B:NondegenerateActualFamily A G hχ,
          ∀κ:Icc k₀ k₁,∀ξ:Kplus,(ξ:Fin N→E)∈K → ActualGeneralKernelAt A G B κ ξ := by
  classical
  obtain ⟨ρ₀,hρ₀,hinside₀,hsep₀,_⟩:=compact_configuration_original_cutoff hΩ hK hsub
  let Kplus:=cthickening (ρ₀/16) K
  obtain ⟨hKp,hKKp,hr,hinsidep,hsepp⟩:=configuration_cthickening_geometry hK hρ₀ hinside₀ hsep₀
  have hsubp:Kplus⊆admissibleConfigurations N Ω:=by
    intro ξ hξ
    refine ⟨fun i=>hinsidep ξ hξ i (mem_ball_self (by positivity)),?_⟩
    intro i j hij heq
    have hi:ξ i∈ball (ξ i) (4*(15*ρ₀/16)):=mem_ball_self (by positivity)
    have hj:ξ i∈ball (ξ j) (4*(15*ρ₀/16)):=by simpa only [heq] using hi
    exact Set.disjoint_left.mp (hsepp ξ hξ i j hij) hi hj
  obtain ⟨ρ,hρ,hinside,hsep,χ,hχinf,hχ,_hχc,hχ01,hχb,hχone,hnear,hχcut,hχ3⟩:=
    compact_configuration_original_cutoff hΩ hKp hsubp
  obtain ⟨ζ,hζ,hζabs,hone,hcut⟩:=exists_unique_zero_transport_cutoff hρ
  obtain ⟨H,Cg,PA,Ccorr,C,hH,hCg,hPA,hCc,hC,hA⟩:=
    actual_C1_reduced_family_exists hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hKp
      hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hχone hχcut hζ hζabs hone hcut
  obtain ⟨G,hGc,hG⟩:=exists_compact_dirichlet_operator_graph hΩ hb hg
  obtain ⟨PB,_hPB,hB⟩:=chosen_reduced_family_nondegenerate_data hΩ hb hg hholder hα₀ hα₀1
    hJ hk₀ hk hm hρ hH hCg.le hCc hKp hsubp hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ hnear hχone hχ3 G hG
  obtain ⟨PE,_hPE,hE⟩:=actual_family_general_kernel_equiv (C:=C) hΩ hb hg hholder hα₀ hα₀1
    hJ hk₀ hk hm hρ hH hCg.le hCc hKp hsubp hinside hsep hσ hσ2 hη hη1 hηm
    hχ01 hχ hnear hχone hχcut
  let P:=max PA (max PB PE)
  refine ⟨Kplus,hKp,hKKp,hsubp,ρ,H,Cg,P,Ccorr,C,χ,hρ,hH,hCg,
    hPA.trans_le (le_max_left _ _),hCc,hC,hinside,hsep,hχinf,hχ01,hnear,hχone,hχcut,
    hχ,G,hGc,hG,?_⟩
  intro p hp
  let A:=Classical.choice (hA p ((le_max_left _ _).trans hp))
  let B:=Classical.choice (hB p ((le_max_left _ _).trans ((le_max_right _ _).trans hp)) A)
  refine ⟨A,B,?_⟩
  intro κ ξ hξ hzero
  exact hE p ((le_max_right _ _).trans ((le_max_right _ _).trans hp)) A G hG B κ ξ (hKKp hξ) hzero

end PlanarArxiv.Construction
