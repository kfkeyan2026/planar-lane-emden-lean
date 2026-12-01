import RefinedCanonicalMatchingError
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperRefinedMatchingDifferences
import PaperReducedCanonicalMatchingJetBounds

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.Matching
open scoped NNReal
namespace PlanarArxiv.Construction
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge C1Algebra
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The canonical matching error bounds hold for every actual tube branch,
by equality on a neighborhood before differentiating. -/
theorem uniform_actual_matching_error_first_jet {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations n Ω) :
    let R := canonicalRobin hΩ hb hgraph
    let G := fun x q => canonicalGreen hΩ hb hgraph (x,q)
    ∃ P C : ℝ, 1 < P ∧ 0 < C ∧ ∀ p κ : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
      ∀ z : (Fin n → Plane) → Fin n → ℝ×ℝ, ∀ ξ ∈ K,
      (∀ᶠ β in 𝓝 ξ, ‖z β-leadingConfiguration κ R G β‖ ≤ 1 ∧
        matchingSystem p κ R G β (z β) = 0) →
      ContDiffAt ℝ 1 z ξ ∧
      DifferentiableAt ℝ (fun β => z β-leadingConfiguration κ R G β) ξ ∧
      ‖z ξ-leadingConfiguration κ R G ξ‖ ≤ C/p ∧
      ‖fderiv ℝ (fun β => z β-leadingConfiguration κ R G β) ξ‖ ≤ C/p ∧
      ∀ i, BoundAt (fun β => (z β i).2-radialT κ) ξ (C/p) := by
  dsimp only
  obtain ⟨U,P,C,hU,hKU,hUc,_hP,hC,hbranch⟩ :=
    actual_full_matching hΩ hb hgraph hk₀ hk hK hsub
  refine ⟨max 2 P,C,(show (1:ℝ)<2 by norm_num).trans_le (le_max_left _ _),hC,?_⟩
  intro p κ hp hκ z ξ hξ hnear
  obtain ⟨_hp,_hq,Z,_hZOn,hZ⟩ := hbranch p κ ((le_max_right _ _).trans hp) hκ
  have he : z =ᶠ[𝓝 ξ] Z := by
    filter_upwards [hnear,hU.mem_nhds (hKU hξ)] with β hβ hβU
    exact (hZ β hβU).2.2.2.2.2 (z β) hβ.1 hβ.2
  obtain ⟨hZc,hZv,_hZt,_hZe,hZD,_hZu⟩ := hZ ξ (hKU hξ)
  have hzc := hZc.congr_of_eventuallyEq he
  have hR : ∀ i, ContDiffAt ℝ 1 (canonicalRobin hΩ hb hgraph) (ξ i) := by
    intro i
    exact ((canonicalRobin_contDiffOn_one hΩ hb hgraph) _ ((hsub hξ).1 i)).contDiffAt
      (hΩ.mem_nhds ((hsub hξ).1 i))
  have hopen : IsOpen {y : Plane×Plane | y.1∈Ω ∧ y.2∈Ω ∧ y.1≠y.2} :=
    (hΩ.preimage continuous_fst).inter ((hΩ.preimage continuous_snd).inter
      (isOpen_ne_fun continuous_fst continuous_snd))
  have hG : ∀ i j, i≠j → ContDiffAt ℝ 1
      (fun y : Plane×Plane => canonicalGreen hΩ hb hgraph (y.1,y.2)) (ξ i,ξ j) := by
    intro i j hij
    have hm : (ξ i,ξ j)∈{y : Plane×Plane | y.1∈Ω ∧ y.2∈Ω ∧ y.1≠y.2} :=
      ⟨(hsub hξ).1 i,(hsub hξ).1 j,(hsub hξ).2 i j hij⟩
    exact ((canonicalGreen_contDiffOn_one hΩ hb hgraph) _ hm).contDiffAt (hopen.mem_nhds hm)
  have hl := leadingConfiguration_contDiffAt (G:=fun x q=>canonicalGreen hΩ hb hgraph (x,q)) κ hR hG
  have hdiff := (hzc.sub hl).differentiableAt (by norm_num)
  have hv : ‖z ξ-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
      (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) ξ‖ ≤ C/p := by
    rw [he.self_of_nhds]; exact hZv
  have hderr : (fun β => z β-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
      (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β) =ᶠ[𝓝 ξ]
      (fun β => Z β-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
      (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β) := by
    filter_upwards [he] with β hβ
    rw [hβ]
  have hd : ‖fderiv ℝ (fun β => z β-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
      (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β) ξ‖ ≤ C/p := by
    rw [hderr.fderiv_eq (𝕜:=ℝ)]; exact hZD
  refine ⟨hzc,hdiff,hv,hd,?_⟩
  intro i
  let Q : (Fin n → ℝ×ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.proj i)
  have hQ : ‖Q‖ ≤ 1 := by
    apply Q.opNorm_le_bound (by norm_num)
    intro y
    change ‖(y i).2‖ ≤ 1*‖y‖
    simpa only [one_mul] using (norm_snd_le (y i)).trans (norm_le_pi_norm y i)
  have hh := boundAt_clm_postcompose Q hQ hdiff hv hd
  change BoundAt (fun β => (z β i).2-radialT κ) ξ (C/p) at hh
  exact hh

end PlanarArxiv.Construction
