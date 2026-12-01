import RefinedActualCoefficientExpansion
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperRefinedCanonicalAmplitudeRatios

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching Matching.C1Algebra MatchingGreen ProjectionCell Geometric
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The exact coefficients of the actual matched Green fields satisfy both
refined ratio expansions, in the genuine configuration first jet. Constants
precede p, kappa, the branch and its configuration; every branch is identified
by the original matching equations on a neighborhood. -/
theorem uniform_actual_exact_coefficient_ratio_expansion {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations n Ω) :
    let R := canonicalRobin hΩ hb hgraph
    let G := fun x q => canonicalGreen hΩ hb hgraph (x,q)
    ∃ P C : ℝ, 1 < P ∧ 0 < C ∧ ∀ p κ : ℝ, P ≤ p → κ∈Icc k₀ k₁ →
      ∀ hp : 1 < p, ∀ hq : 1 < κ*p,
      ∀ z : (Fin n → Plane) → Fin n → ℝ×ℝ, ∀ ξ ∈ K,
      (∀ᶠ β in 𝓝 ξ, ‖z β-leadingConfiguration κ R G β‖ ≤ 1 ∧
        matchingSystem p κ R G β (z β) = 0) → ∀ i j,
      BoundAt (fun β => exactOuterAlpha p κ (z β j).1 (z β j).2 hp hq /
        exactOuterAlpha p κ (z β i).1 (z β i).2 hp hq - 1 -
        4*Real.pi/(κ*p)*(configurationPhi R G β j-configurationPhi R G β i)) ξ (C/p^2) ∧
      BoundAt (fun β => exactOuterBeta p κ (z β j).1 (z β j).2 hp hq /
        exactOuterBeta p κ (z β i).1 (z β i).2 hp hq - 1 -
        4*Real.pi/p*(configurationPhi R G β j-configurationPhi R G β i)) ξ (C/p^2) := by
  dsimp only
  obtain ⟨P₁,A,hP₁,hA,hamp⟩ :=
    uniform_actual_amplitude_ratios_second_order hΩ hb hgraph hJ hk₀ hk hK hsub
  obtain ⟨P₂,B,_hP₂,hB,hmass⟩ :=
    uniform_actual_matched_mass_ratios hΩ hb hgraph hJ hk₀ hk hK hsub
  refine ⟨max P₁ P₂,A+2*Real.exp 1*B,hP₁.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ hpP hκ hp hq z ξ hξ hnear i j
  obtain ⟨hAU,hAV,hAUbound,hAVbound⟩ :=
    hamp p κ ((le_max_left _ _).trans hpP) hκ z ξ hξ hnear i j
  obtain ⟨hMU,hMV⟩ := hmass p κ ((le_max_right _ _).trans hpP) hκ hp hq z ξ hξ hnear i j
  have hU := product_refined_ratio_boundAt hAUbound hMU hAU
  have hV := product_refined_ratio_boundAt hAVbound hMV hAV
  have hrat (β : Fin n → Plane) := exact_outer_coefficient_ratios p κ
    (z β i).1 (z β j).1 (z β i).2 (z β j).2 hp hq
  have hampid (β : Fin n → Plane) := actual_amplitude_ratios p (κ*p)
    (p*concentrationRate κ) (z β i).1 (z β j).1
  constructor
  · convert hU using 1
    funext β
    rw [(hrat β).1, (hampid β).1]
  · convert hV using 1
    funext β
    rw [(hrat β).2, (hampid β).2]

end PlanarArxiv.Construction
