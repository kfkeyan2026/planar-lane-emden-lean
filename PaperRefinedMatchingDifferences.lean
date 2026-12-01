import RefinedMatchingDifferences
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import MatchingComplete
import TransportMatchingAlgebra
import MatchingCoefficientJets

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set RadialShooting
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.Matching
open scoped NNReal
namespace PlanarArxiv.Construction
open C1Algebra MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Projection of the actual matching error preserves its true first jet. -/
theorem refined_matching_difference_bounds {n : ℕ} {p κ C : ℝ}
    (hp : 0 < p) {R : Plane → ℝ} {G : Plane → Plane → ℝ}
    {z : (Fin n → Plane) → (Fin n → ℝ × ℝ)} {ξ : Fin n → Plane}
    (he : DifferentiableAt ℝ (fun β => z β - leadingConfiguration κ R G β) ξ)
    (hv : ‖z ξ - leadingConfiguration κ R G ξ‖ ≤ C / p)
    (hd : ‖fderiv ℝ (fun β => z β - leadingConfiguration κ R G β) ξ‖ ≤ C / p) :
    (∀ i, BoundAt (fun β => physicalMatchingS p κ z i β -
      (massRatioParameter globalSolution κ + radialT κ / p)) ξ (C / p^2)) ∧
    (∀ i j, BoundAt (fun β => physicalMatchingS p κ z j β -
      physicalMatchingS p κ z i β) ξ (2*C / p^2)) ∧
    (∀ i j, BoundAt (fun β => physicalMatchingL p κ z j β -
      physicalMatchingL p κ z i β -
      2*Real.pi*(configurationPhi R G β j - configurationPhi R G β i)) ξ (2*C/p)) := by
  let Q (i : Fin n) (b : Bool) : (Fin n → ℝ × ℝ) →L[ℝ] ℝ :=
    (if b then ContinuousLinearMap.snd ℝ ℝ ℝ else ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.proj i)
  have hQ : ∀ i b, ‖Q i b‖ ≤ 1 := by
    intro i b
    apply (Q i b).opNorm_le_bound (by norm_num)
    intro y
    cases b
    · change ‖(y i).1‖ ≤ 1 * ‖y‖
      simpa only [one_mul] using
        (norm_fst_le (y i)).trans (norm_le_pi_norm y i)
    · change ‖(y i).2‖ ≤ 1 * ‖y‖
      simpa only [one_mul] using
        (norm_snd_le (y i)).trans (norm_le_pi_norm y i)
  have hcoord (i : Fin n) (b : Bool) := boundAt_clm_postcompose (Q i b) (hQ i b) he hv hd
  have hs : ∀ i, BoundAt (fun β => physicalMatchingS p κ z i β -
      (massRatioParameter globalSolution κ + radialT κ / p)) ξ (C / p^2) := by
    intro i
    have hh := boundAt_const_mul p⁻¹ (hcoord i true)
    have hid : (fun β => p⁻¹ * Q i true (z β - leadingConfiguration κ R G β)) =
        (fun β => physicalMatchingS p κ z i β -
          (massRatioParameter globalSolution κ + radialT κ / p)) := by
      funext β
      dsimp [Q, leadingConfiguration, physicalMatchingS]
      ring
    rw [hid, abs_of_pos (inv_pos.mpr hp)] at hh
    convert hh using 1
    ring
  refine ⟨hs, ?_, ?_⟩
  · intro i j
    have hh := boundAt_sub (hs j) (hs i)
    have hid : (fun β => (physicalMatchingS p κ z j β -
        (massRatioParameter globalSolution κ + radialT κ / p)) -
        (physicalMatchingS p κ z i β -
        (massRatioParameter globalSolution κ + radialT κ / p))) =
        (fun β => physicalMatchingS p κ z j β - physicalMatchingS p κ z i β) := by
      funext β; ring
    rw [hid] at hh
    convert hh using 1
    ring
  · intro i j
    have hh := boundAt_sub (hcoord j false) (hcoord i false)
    have hid : (fun β => Q j false (z β - leadingConfiguration κ R G β) -
        Q i false (z β - leadingConfiguration κ R G β)) =
        (fun β => physicalMatchingL p κ z j β - physicalMatchingL p κ z i β -
          2*Real.pi*(configurationPhi R G β j - configurationPhi R G β i)) := by
      funext β
      dsimp [Q, leadingConfiguration, physicalMatchingL]
      ring
    rw [hid] at hh
    convert hh using 1
    ring

/-- The same actual canonical branch has a common shape to order p^-2,
including its true center derivative. No difference or derivative estimate
is supplied as an assumption. -/
theorem actual_refined_matching_differences {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations n Ω) :
    let R := canonicalRobin hΩ hb hgraph
    let G := fun x q => canonicalGreen hΩ hb hgraph (x,q)
    ∃ (U : Set (Fin n → Plane)) (P C : ℝ),
      IsOpen U ∧ K ⊆ U ∧ closure U ⊆ admissibleConfigurations n Ω ∧
      0 < P ∧ 0 < C ∧ ∀ p κ : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
        1 < p ∧ 1 < κ*p ∧ ∃ z : (Fin n → Plane) → (Fin n → ℝ×ℝ),
          ContDiffOn ℝ 1 z U ∧ ∀ ξ ∈ U,
            ContDiffAt ℝ 1 z ξ ∧ matchingSystem p κ R G ξ (z ξ) = 0 ∧
            ‖z ξ-leadingConfiguration κ R G ξ‖ < 1 ∧
            (∀ y, ‖y-leadingConfiguration κ R G ξ‖ ≤ 1 →
              matchingSystem p κ R G ξ y = 0 → y = z ξ) ∧
            (∀ i, BoundAt (fun β => physicalMatchingS p κ z i β -
              (massRatioParameter globalSolution κ + radialT κ / p)) ξ (C / p^2)) ∧
            (∀ i j, BoundAt (fun β => physicalMatchingS p κ z j β -
              physicalMatchingS p κ z i β) ξ (2*C / p^2)) ∧
            (∀ i j, BoundAt (fun β => physicalMatchingL p κ z j β -
              physicalMatchingL p κ z i β -
              2*Real.pi*(configurationPhi R G β j - configurationPhi R G β i)) ξ (2*C/p)) := by
  dsimp only
  obtain ⟨U,P,C,hU,hKU,hUc,hP,hC,hbranch⟩ :=
    actual_full_matching hΩ hb hgraph hk₀ hk hK hsub
  refine ⟨U,P,C,hU,hKU,hUc,hP,hC,?_⟩
  intro p κ hp hκ
  obtain ⟨hp1,hq1,z,hzOn,hz⟩ := hbranch p κ hp hκ
  refine ⟨hp1,hq1,z,hzOn,?_⟩
  intro ξ hξ
  obtain ⟨hc,hv,ht,he,hd,hu⟩ := hz ξ hξ
  have hadm := hUc (subset_closure hξ)
  have hR : ∀ i, ContDiffAt ℝ 1 (canonicalRobin hΩ hb hgraph) (ξ i) := by
    intro i
    exact ((canonicalRobin_contDiffOn_one hΩ hb hgraph) _ (hadm.1 i)).contDiffAt
      (hΩ.mem_nhds (hadm.1 i))
  have hopen : IsOpen {y : Plane×Plane | y.1∈Ω ∧ y.2∈Ω ∧ y.1≠y.2} :=
    (hΩ.preimage continuous_fst).inter ((hΩ.preimage continuous_snd).inter
      (isOpen_ne_fun continuous_fst continuous_snd))
  have hG : ∀ i j, i≠j → ContDiffAt ℝ 1
      (fun y : Plane×Plane => canonicalGreen hΩ hb hgraph (y.1,y.2)) (ξ i,ξ j) := by
    intro i j hij
    have hm : (ξ i,ξ j)∈{y : Plane×Plane | y.1∈Ω ∧ y.2∈Ω ∧ y.1≠y.2} :=
      ⟨hadm.1 i,hadm.1 j,hadm.2 i j hij⟩
    exact ((canonicalGreen_contDiffOn_one hΩ hb hgraph) _ hm).contDiffAt (hopen.mem_nhds hm)
  have hlead := leadingConfiguration_contDiffAt (G:=fun x q=>canonicalGreen hΩ hb hgraph (x,q)) κ hR hG
  exact ⟨hc,he,ht,hu,refined_matching_difference_bounds (zero_lt_one.trans hp1)
    ((hc.sub hlead).differentiableAt (by norm_num)) hv hd⟩

end PlanarArxiv.Construction


