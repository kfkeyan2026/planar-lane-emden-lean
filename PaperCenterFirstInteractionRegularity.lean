import CenterFirstInteractionRegularity
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperRefinedInteractionKernels

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The literal vector interaction term has genuine full configuration C1 regularity. -/
theorem canonicalRefinedInteractionVector_contDiffAt {N : ℕ} {Ω : Set E}
    [CompactSpace (closure Ω)] (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {ξ : Fin N → E}
    (hξ : ξ ∈ admissibleConfigurations N Ω) :
    ContDiffAt ℝ 1 (fun β i => canonicalRefinedInteractionTerm hΩ hb hg β i) ξ := by
  exact contDiffAt_pi.mpr (fun i => canonicalRefinedInteractionTerm_contDiffAt hΩ hb hg hholder hα₀ hα₀1 hξ i)

/-- Compactness gives one true value/derivative bound for the whole interaction vector. -/
theorem canonicalRefinedInteractionVector_uniform_first_jet {N : ℕ} {Ω : Set E}
    [CompactSpace (closure Ω)] (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {K : Set (Fin N → E)} (hK : IsCompact K) (hsub : K ⊆ admissibleConfigurations N Ω) :
    ∃ B : ℝ, 0 < B ∧ ∀ ξ ∈ K,
      ‖(fun i => canonicalRefinedInteractionTerm hΩ hb hg ξ i)‖ +
        ‖fderiv ℝ (fun β i => canonicalRefinedInteractionTerm hΩ hb hg β i) ξ‖ ≤ B := by
  let S : (Fin N → E) → (Fin N → E) := fun β i => canonicalRefinedInteractionTerm hΩ hb hg β i
  have hc : ∀ ξ ∈ K, ContDiffAt ℝ 1 S ξ := fun ξ hξ =>
    canonicalRefinedInteractionVector_contDiffAt hΩ hb hg hholder hα₀ hα₀1 (hsub hξ)
  have hn : ContinuousOn (fun ξ => ‖S ξ‖ + ‖fderiv ℝ S ξ‖) K := by
    intro ξ hξ
    exact ((hc ξ hξ).continuousAt.norm.add
      ((hc ξ hξ).continuousAt_fderiv (by norm_num)).norm).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hn
  refine ⟨1 + |B|, by positivity, ?_⟩
  intro ξ hξ
  have hh := hB ξ hξ
  rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hh
  exact hh.trans (by linarith [le_abs_self B])

/-- The first-order center expansion uses the actual S, with a geometric
Lipschitz constant selected before p, kappa, and the chosen zero. -/
theorem canonicalRefinedInteractionVector_compact_lipschitz {N : ℕ} {Ω : Set E}
    [CompactSpace (closure Ω)] (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {K : Set (Fin N → E)} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hsub : K ⊆ admissibleConfigurations N Ω) :
    ∃ B : ℝ, 0 < B ∧
      (∀ ξ ∈ K, ‖(fun i => canonicalRefinedInteractionTerm hΩ hb hg ξ i)‖ ≤ B) ∧
      (∀ ξ ∈ K, ∀ β ∈ K,
        ‖(fun i => canonicalRefinedInteractionTerm hΩ hb hg ξ i) -
          (fun i => canonicalRefinedInteractionTerm hΩ hb hg β i)‖ ≤ B * ‖ξ - β‖) := by
  obtain ⟨B, hB, hj⟩ := canonicalRefinedInteractionVector_uniform_first_jet hΩ hb hg hholder hα₀ hα₀1 hK hsub
  let S : (Fin N → E) → (Fin N → E) := fun β i => canonicalRefinedInteractionTerm hΩ hb hg β i
  have hd : ∀ ξ ∈ K, HasFDerivWithinAt S (fderiv ℝ S ξ) K ξ := by
    intro ξ hξ
    exact ((canonicalRefinedInteractionVector_contDiffAt hΩ hb hg hholder hα₀ hα₀1 (hsub hξ)).differentiableAt
      (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  have hb' : ∀ ξ ∈ K, ‖fderiv ℝ S ξ‖ ≤ B := by
    intro ξ hξ
    exact (le_add_of_nonneg_left (norm_nonneg (S ξ))).trans (hj ξ hξ)
  refine ⟨B, hB, ?_, ?_⟩
  · intro ξ hξ
    exact (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ S ξ))).trans (hj ξ hξ)
  · intro ξ hξ β hβ
    exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb' hβ hξ

end PlanarArxiv.Construction
