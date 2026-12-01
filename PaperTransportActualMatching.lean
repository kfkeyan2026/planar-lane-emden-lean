import PaperConstructionMatching
import TransportMatchingAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport PlanarPDE.NormalizedBoundary
open MatchingGreen RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual canonical matching branch has the differentiated L/s estimate
from Lemma 4.2. Constants precede p, kappa, the configuration and its component.
This is only the matching clause; it makes no assertion about transported
projection or residual derivatives. -/
theorem actual_differentiated_matching {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations n Ω) :
    let R := canonicalRobin hΩ hb hgraph
    let G := fun x ξ => canonicalGreen hΩ hb hgraph (x, ξ)
    ∃ (U : Set (Fin n → Plane)) (P C : ℝ),
      IsOpen U ∧ K ⊆ U ∧ closure U ⊆ admissibleConfigurations n Ω ∧
      0 < P ∧ 0 < C ∧ ∀ p κ : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
        1 < p ∧ 1 < κ*p ∧ ∃ z : (Fin n → Plane) → (Fin n → ℝ×ℝ),
          ContDiffOn ℝ 1 z U ∧
          (∀ ξ ∈ U, ContDiffAt ℝ 1 z ξ ∧
            matchingSystem p κ R G ξ (z ξ) = 0 ∧
            ‖z ξ-leadingConfiguration κ R G ξ‖ < 1 ∧
            ∀ y : Fin n → ℝ×ℝ, ‖y-leadingConfiguration κ R G ξ‖ ≤ 1 →
              matchingSystem p κ R G ξ y = 0 → y = z ξ) ∧
          ∀ ξ ∈ K, ∀ j : Fin n,
            ‖fderiv ℝ (physicalMatchingL p κ z j) ξ‖ +
              p^2*‖fderiv ℝ (physicalMatchingS p κ z j) ξ‖ ≤ C := by
  dsimp only
  have hR : ∀ ξ ∈ K, ∀ i,
      ContDiffAt ℝ 1 (canonicalRobin hΩ hb hgraph) (ξ i) := by
    intro ξ hξ i
    exact ((canonicalRobin_contDiffOn_one hΩ hb hgraph) (ξ i) ((hsub hξ).1 i)).contDiffAt
      (hΩ.mem_nhds ((hsub hξ).1 i))
  have hopen : IsOpen {y : Plane×Plane | y.1 ∈ Ω ∧ y.2 ∈ Ω ∧ y.1 ≠ y.2} :=
    (hΩ.preimage continuous_fst).inter ((hΩ.preimage continuous_snd).inter
      (isOpen_ne_fun continuous_fst continuous_snd))
  have hG : ∀ ξ ∈ K, ∀ i j, i ≠ j →
      ContDiffAt ℝ 1 (fun y : Plane×Plane => canonicalGreen hΩ hb hgraph (y.1,y.2))
        (ξ i,ξ j) := by
    intro ξ hξ i j hij
    have hpair : (ξ i,ξ j) ∈ {y : Plane×Plane | y.1 ∈ Ω ∧ y.2 ∈ Ω ∧ y.1 ≠ y.2} :=
      ⟨(hsub hξ).1 i, (hsub hξ).1 j, (hsub hξ).2 i j hij⟩
    exact ((canonicalGreen_contDiffOn_one hΩ hb hgraph) (ξ i,ξ j) hpair).contDiffAt
      (hopen.mem_nhds hpair)
  obtain ⟨A,hA,hlead⟩ := leadingConfiguration_uniform_C1 (k₁ := k₁)
    (G := fun x ξ => canonicalGreen hΩ hb hgraph (x,ξ)) hk₀ hK hR hG
  obtain ⟨U,P,B,hU,hKU,hUc,hP,hB,hbranch⟩ := actual_full_matching hΩ hb hgraph hk₀ hk hK hsub
  refine ⟨U,P,A+2*B,hU,hKU,hUc,hP,by positivity,?_⟩
  intro p κ hp hκ
  obtain ⟨hp1,hq1,z,hzOn,hz⟩ := hbranch p κ hp hκ
  refine ⟨hp1,hq1,z,hzOn,?_,?_⟩
  · intro ξ hξ
    obtain ⟨hc,_hv,hr,he,_hd,hu⟩ := hz ξ hξ
    exact ⟨hc,he,hr,hu⟩
  · intro ξ hξ j
    obtain ⟨hc,_hv,_hr,_he,hd,_hu⟩ := hz ξ (hKU hξ)
    exact physical_matching_derivative_bound hp1.le hc
      (leadingConfiguration_contDiffAt (G := fun x ξ => canonicalGreen hΩ hb hgraph (x,ξ))
        κ (hR ξ hξ) (hG ξ hξ))
      (hlead κ hκ ξ hξ).2 hd j

end PlanarArxiv.Construction
