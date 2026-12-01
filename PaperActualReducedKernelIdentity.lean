import PaperActualReverseGramDomination
import ConstructedNondegenerateMatrix
import ConstructedNondegenerateMultiplierDerivative
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperContinuousDirichletRegularity
import PaperConstructedNondegenerateForceDomination
import ConstructedNondegenerateDerivativeDomination
import PaperConstructedNondegenerateChosenFamily

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ConstructedNondegenerate
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell Geometric
  ReducedEquations TransportCorrection Matching ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Equality of the two actual derivative kernels, without assuming
that either derivative is injective. -/
theorem actual_force_multiplier_kernel_identity {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg m η Ccorr C:ℝ}
    (hk₀:0 < k₀) (hk:k₀ ≤ k₁) (hρ:0 < ρ) (hH:0 ≤ H)
    (hCg:0 ≤ Cg) (hm:2 < m) (hη:0 < η) (hCc:0 ≤ Ccorr)
    {K:Set (Fin N→E)}
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {χ:ℝ→ℝ} (hχ:ContDiff ℝ 2 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχ01:∀s,χ s∈Icc (0:ℝ) 1) (hcut:∀s,2*ρ ≤ s→χ s=0) :
    ∃P:ℝ,0 < P ∧∀p≥P,
      ∀A:ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K,
      ∀G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ),
      ∀B:NondegenerateActualFamily A G hχ,∀κ:Icc k₀ k₁,∀ξ:K,
      (ξ:Fin N→E)∈interior K → (A.a (κ,ξ)).c=0 →
      ∀v:Fin N→E,
        fderiv ℝ (A.ambientForce κ) ξ v=0 ↔ (fderiv ℝ (B.T κ) ξ v).2=0 := by
  obtain ⟨PF,hPF,hforward⟩ := actual_force_multiplier_domination hΩ hb hg hk₀ hk hρ hH
    hCg hm hη hCc hinside hsep (hχ.of_le (by norm_num)) hnear hχ01 hcut
  obtain ⟨PC,hPC,hreverse⟩ := actual_multiplier_force_domination hΩ hb hg hk₀ hk hρ hH
    hCg hm hη hCc hinside hsep (hχ.of_le (by norm_num)) hnear hχ01 hcut
  refine ⟨max PF PC,hPF.trans_le (le_max_left _ _),?_⟩
  intro p hp A G B κ ξ hξ hc0
  obtain ⟨CF,hCF,hFb⟩ := hforward p ((le_max_left _ _).trans hp) κ
  obtain ⟨CC,hCC,hCb⟩ := hreverse p ((le_max_right _ _).trans hp) κ
  let c := fun β=>(B.T κ β).2
  let Dc : (Fin N→E)→L[ℝ](Fin N×Fin 2→ℝ) :=
    (ContinuousLinearMap.snd ℝ ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (Fin N×Fin 2→ℝ)).comp
      (fderiv ℝ (B.T κ) ξ)
  have ht := ((B.total_C1 κ ξ hξ).contDiffAt (isOpen_interior.mem_nhds hξ)).differentiableAt
    (by norm_num)
  have hcd : HasFDerivAt c Dc ξ := ht.hasFDerivAt.snd
  have hcbase : c ξ=0 := (B.total_eq κ ξ).2.trans hc0
  have he (β:K) : c β=A.c (κ,β) := (B.total_eq κ β).2.trans (A.ha (κ,β)).2.2
  have hF0 : A.ambientForce κ ξ=0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    have hh := hFb A ξ
    rw [←he ξ,hcbase,norm_zero,mul_zero] at hh
    exact hh
  have hFbound : ∀ᶠβ in 𝓝 (ξ:Fin N→E),‖A.ambientForce κ β‖≤CF*‖c β‖ := by
    filter_upwards [isOpen_interior.mem_nhds hξ] with β hβ
    simpa only [he ⟨β,interior_subset hβ⟩] using hFb A ⟨β,interior_subset hβ⟩
  have hCbound : ∀ᶠβ in 𝓝 (ξ:Fin N→E),‖c β‖≤CC*‖A.ambientForce κ β‖ := by
    filter_upwards [isOpen_interior.mem_nhds hξ] with β hβ
    simpa only [he ⟨β,interior_subset hβ⟩] using hCb A ⟨β,interior_subset hβ⟩
  have hFd := ((A.ambientForce_contDiffAt κ ξ.property).differentiableAt (by norm_num)).hasFDerivAt
  intro v
  exact ⟨derivative_kernel_of_local_domination hcd hFd hcbase hF0 hCC hCbound v,
    derivative_kernel_of_local_domination hFd hcd hF0 hcbase hCF hFbound v⟩

end PlanarArxiv.Construction
