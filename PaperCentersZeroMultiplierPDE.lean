import CentersZeroMultiplierPDE
import PaperActualReducedFamilyData
import PaperNonlinearCorrectedClassical
import ResidualProjectionPositiveBase

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter InnerProductSpace
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Vanishing actual common multipliers yields the original, untruncated
Lane--Emden equations for the very same corrected functions. Nonnegativity
is proved by the maximum principle; strict positivity is a separate step. -/
theorem actual_correction_zero_multiplier_pde {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)}
    {d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K}
    {χ : ℝ → ℝ} {η C : ℝ} (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1)
    (a : ActualNonlinearCorrection d χ η C) (hcz : ∀ j, a.c j = 0) :
    ContDiffOn ℝ 2 (fun x => d.sumU x+a.φ x) Ω ∧
    ContDiffOn ℝ 2 (fun x => d.sumV x+a.ψ x) Ω ∧
    (∀ x ∈ closure Ω, 0 ≤ d.sumU x+a.φ x ∧ 0 ≤ d.sumV x+a.ψ x) ∧
    (∀ x ∈ frontier Ω, d.sumU x+a.φ x = 0 ∧ d.sumV x+a.ψ x = 0) ∧
    ∀ x ∈ Ω,
      -Laplacian.laplacian (fun y => d.sumU y+a.φ y) x = (d.sumV x+a.ψ x)^d.p ∧
      -Laplacian.laplacian (fun y => d.sumV y+a.ψ y) x = (d.sumU x+a.φ x)^(d.κ*d.p) := by
  obtain ⟨hU2,hV2,hPDE⟩ := actual_nonlinear_correction_classical hχ hnear a
  have hU : ∀ x ∈ closure Ω, 0 ≤ d.sumU x+a.φ x := by
    apply interior_classical_zero_dirichlet_nonneg hΩ hb a.correctedU_C1.continuousOn hU2 a.correctedU_zero
    intro x hx
    rw [(hPDE x hx).1]
    simp only [hcz, zero_mul, Finset.sum_const_zero, add_zero]
    exact Real.rpow_nonneg (le_max_right _ _) _
  have hV : ∀ x ∈ closure Ω, 0 ≤ d.sumV x+a.ψ x := by
    apply interior_classical_zero_dirichlet_nonneg hΩ hb a.correctedV_C1.continuousOn hV2 a.correctedV_zero
    intro x hx
    rw [(hPDE x hx).2]
    simp only [hcz, zero_mul, Finset.sum_const_zero, add_zero]
    exact Real.rpow_nonneg (le_max_right _ _) _
  refine ⟨hU2,hV2,fun x hx => ⟨hU x hx,hV x hx⟩,
    fun x hx => ⟨a.correctedU_zero hx,a.correctedV_zero hx⟩,?_⟩
  intro x hx
  simpa only [hcz, zero_mul, Finset.sum_const_zero, add_zero,
    max_eq_left (hU x (subset_closure hx)),max_eq_left (hV x (subset_closure hx))] using hPDE x hx

namespace ActualReducedFamily
variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
  {hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x}
  {k₀ k₁ ρ H Cg m η M Cc p : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}

/-- The same-family interface used by the selected actual centers. -/
theorem zero_multiplier_original_pde
    (a : ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K)
    (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1)
    (t : Icc k₀ k₁ × K) (hcz : ∀ j, a.c t j = 0) :
    ContDiffOn ℝ 2 (a.correctedU t) Ω ∧ ContDiffOn ℝ 2 (a.correctedV t) Ω ∧
    (∀ x ∈ closure Ω, 0 ≤ a.correctedU t x ∧ 0 ≤ a.correctedV t x) ∧
    (∀ x ∈ frontier Ω, a.correctedU t x = 0 ∧ a.correctedV t x = 0) ∧
    ∀ x ∈ Ω,
      -Laplacian.laplacian (a.correctedU t) x = (a.correctedV t x)^p ∧
      -Laplacian.laplacian (a.correctedV t) x = (a.correctedU t x)^((t.1 : ℝ)*p) := by
  have hh := actual_correction_zero_multiplier_pde hχ hnear
    (a.toCorrection hχ.continuous t) hcz
  change ContDiffOn ℝ 2 (a.correctedU t) Ω ∧ ContDiffOn ℝ 2 (a.correctedV t) Ω ∧
    (∀ x ∈ closure Ω, 0 ≤ a.correctedU t x ∧ 0 ≤ a.correctedV t x) ∧
    (∀ x ∈ frontier Ω, a.correctedU t x = 0 ∧ a.correctedV t x = 0) ∧
    (∀ x ∈ Ω,
      -Laplacian.laplacian (a.correctedU t) x = (a.correctedV t x)^(a.d t).p ∧
      -Laplacian.laplacian (a.correctedV t) x = (a.correctedU t x)^((a.d t).κ*(a.d t).p)) at hh
  simpa only [a.hdp t,a.hdk t] using hh

end ActualReducedFamily
end PlanarArxiv.Construction
