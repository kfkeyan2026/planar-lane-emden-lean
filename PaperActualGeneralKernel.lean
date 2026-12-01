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

/-- Uniform actual kernel isomorphism at every interior reduced zero, including degenerate zeros. -/
theorem actual_family_general_kernel_equiv {N:ℕ} {Ω:Set E} [CompactSpace (closure Ω)]
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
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
    ∃P:ℝ,0 < P ∧∀p≥P,
      ∀A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K,
      ∀G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ),
      ClosedDirichletGraph G →
      ∀B:NondegenerateActualFamily A G hχ,∀κ:Icc k₀ k₁,∀ξ:K,
      (ξ:Fin N→E)∈interior K → A.ambientForce κ ξ=0 →
      let L := ContinuousLinearMap.id ℝ ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) -
        bcfDirichletCompactPart (A.d (κ,ξ)).p ((A.d (κ,ξ)).κ*(A.d (κ,ξ)).p)
          (A.d (κ,ξ)).hp (A.d (κ,ξ)).hq G (B.T κ ξ).1
      ∃e:LinearMap.ker (fderiv ℝ (A.ambientForce κ) ξ).toLinearMap ≃L[ℝ]
          LinearMap.ker L.toLinearMap,
        ∀v,(e v : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))=
          (fderiv ℝ (B.T κ) ξ (v : Fin N→E)).1 := by
  obtain ⟨ζ,hζ,hζabs,hone,hcut⟩:=exists_unique_zero_transport_cutoff hρ
  obtain ⟨PE,hPE,hE⟩:=actual_family_moment_equiv (C:=C) hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCc
    hK hsub hinside hsep hσ hσ2 hη hη1 hηm hχ01 hχ hnear hχone hχcut hζ hζabs hone hcut
  obtain ⟨PK,_hPK,hkernel⟩:=actual_force_multiplier_kernel_identity (m:=m) (C:=C)
    hΩ hb hg hk₀ hk hρ hH hCg (by linarith) hη hCc.le hinside hsep hχ hnear hχ01 hχcut
  obtain ⟨PC,_hPC,hreverse⟩:=actual_multiplier_force_domination (m:=m) (C:=C)
    hΩ hb hg hk₀ hk hρ hH hCg (by linarith) hη hCc.le hinside hsep
    (hχ.of_le (by norm_num)) hnear hχ01 hχcut
  let P:=max PE (max PK PC)
  refine ⟨P,hPE.trans_le (le_max_left _ _),?_⟩
  intro p hp A G hG B κ ξ hξ hF L
  have hpE:PE≤p:=(le_max_left _ _).trans hp
  have hpK:PK≤p:=(le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpC:PC≤p:=(le_max_right _ _).trans ((le_max_right _ _).trans hp)
  obtain ⟨D,_hD,hbound⟩:=hreverse p hpC κ
  have hcA:A.c (κ,ξ)=0:=by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [hF,norm_zero,mul_zero] using hbound A ξ
  have hc:(A.a (κ,ξ)).c=0:=((A.ha (κ,ξ)).2.2).trans hcA
  obtain ⟨E0,hE0⟩:=hE p hpE A G B κ ξ hξ
  exact B.bcf_kernel_equiv_of_reduced_kernel hG κ ξ hξ hc
    (nativeConfigurationCoordinates N) E0 hE0 (hkernel p hpK A G B κ ξ hξ hc)

end PlanarArxiv.Construction
