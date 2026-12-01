import PaperFullKernelOriginalFamily
import ConstructionParameterSelection
import PaperActualFullKernel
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


def OriginalFullKernelSupply {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (k₀ k₁ m η:ℝ) (K:Set (Fin N→E)) : Prop :=
  let : CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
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
          ∀κ:Icc k₀ k₁,∀ξ:Kplus,(ξ:Fin N→E)∈K → ActualFullKernelAt A G B κ ξ

/-- Original Theorem 5.9. The fixed-physical-coordinate derivative of one
actual ambient solution family identifies the entire reduced kernel with
the original classical and weak Dirichlet kernel, including degenerate zeros
and every boundary point of the original compact configuration set.
Simple zeros have the original nondegeneracy and local isolation conclusion.
Matching exponents, cutoffs, neighborhood and all thresholds are constructed. -/
theorem theorem_5_9 {N:ℕ} [NeZero N] {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    {α₀:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀:0 < α₀) (hα₀1:α₀ < 1) (hconn:IsPreconnected Ω)
    {k₀ k₁:ℝ} (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω) :
    ∃m η:ℝ,2 < m ∧ 0 < η ∧ η < 1 ∧
      OriginalFullKernelSupply hΩ hb (fun x hx=>(hholder x hx).to_C2) k₀ k₁ m η K := by
  obtain ⟨m,l,u,σ,η,hJ,hm0,hm,hσ,hσ2,hη,hη1,hηm⟩:=construction_parameter_selection hk₀ hk
  let : CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  refine ⟨m,η,hm0,hη,hη1,?_⟩
  exact original_full_kernel_family_with_parameters hΩ hb (fun x hx=>(hholder x hx).to_C2)
    hholder hα₀ hα₀1 hconn hJ hk₀ hk hm hσ hσ2 hη hη1 hηm hK hsub

end PlanarArxiv.Construction
