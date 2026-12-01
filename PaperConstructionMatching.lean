import MatchingComplete
import PaperConstructionGreenData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open scoped NNReal
open Set
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem regularPartJoint_contDiffOn_one {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x) :
    ContDiffOn ℝ 1 (regularPartJoint hΩ hb hg) (Ω ×ˢ Ω) :=
  (regularPartJoint_contDiffOn hΩ hb hg).of_le (by norm_num)

theorem canonicalRobin_contDiffOn_one {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x) :
    ContDiffOn ℝ 1 (canonicalRobin hΩ hb hg) Ω :=
  (canonicalRobin_contDiffOn hΩ hb hg).of_le (by norm_num)

theorem canonicalGreen_contDiffOn_one {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x) :
    ContDiffOn ℝ 1 (canonicalGreen hΩ hb hg)
      {z : Plane × Plane | z.1∈Ω ∧ z.2∈Ω ∧ z.1≠z.2} := by
  intro z hz
  exact ((canonicalGreen_contDiffAt hΩ hb hg hz.1 hz.2.1 hz.2.2).of_le
    (by norm_num)).contDiffWithinAt

theorem canonical_matching_robin_eq {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {ξ : Plane} (hξ : ξ∈Ω) :
    canonicalRobin hΩ hΩb hgraph ξ=greenRegularPart hΩ hΩb hgraph ξ hξ ξ :=
  regularPartJoint_eq_greenRegularPart hΩ hΩb hgraph hξ ξ

/-- The original Proposition 3.11 matching backend: for the actual canonical Green and Robin data
on a bounded C2 domain, a common threshold constructs the unique local
matching branch, with genuine uniform value and configuration-derivative
errors of order 1/p. The open neighborhood contains the entire prescribed
compact configuration set. No shooting interval, geometry regularity,
residual bound or differentiable solution branch is assumed. -/
theorem actual_full_matching {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ : ℝ} (hk₀ : 0<k₀) (hk : k₀≤k₁)
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hsub : K⊆admissibleConfigurations n Ω) :
    let R := canonicalRobin hΩ hΩb hgraph
    let G := fun x ξ => canonicalGreen hΩ hΩb hgraph (x,ξ)
    ∃ (U : Set (Fin n → Plane)) (P C : ℝ),
      IsOpen U ∧ K⊆U ∧ closure U⊆admissibleConfigurations n Ω ∧
      0<P ∧ 0<C ∧ ∀ p κ : ℝ,P≤p → κ∈Icc k₀ k₁ →
        1<p ∧ 1<κ*p ∧ ∃ z : (Fin n → Plane) → (Fin n → ℝ×ℝ),
          ContDiffOn ℝ 1 z U ∧ ∀ ξ∈U,
            ContDiffAt ℝ 1 z ξ ∧
            ‖z ξ-leadingConfiguration κ R G ξ‖≤C/p ∧
            ‖z ξ-leadingConfiguration κ R G ξ‖<1 ∧
            matchingSystem p κ R G ξ (z ξ)=0 ∧
            ‖fderiv ℝ (fun η => z η-leadingConfiguration κ R G η) ξ‖≤C/p ∧
            ∀ y : Fin n → ℝ×ℝ,‖y-leadingConfiguration κ R G ξ‖≤1 →
              matchingSystem p κ R G ξ y=0 → y=z ξ := by
  dsimp only
  obtain ⟨m,l,u,_hm,hJ⟩ := matching_parameter_interval_exists hk₀ hk
  obtain ⟨U,hU,hKU,hUc,hUa⟩ := compact_configuration_neighborhood hΩ hK hsub
  have hR : ∀ ξ∈closure U,∀ i,
      ContDiffAt ℝ 1 (canonicalRobin hΩ hΩb hgraph) (ξ i) := by
    intro ξ hξ i
    have hi : ξ i∈Ω := (hUa hξ).1 i
    exact ((canonicalRobin_contDiffOn_one hΩ hΩb hgraph) (ξ i) hi).contDiffAt (hΩ.mem_nhds hi)
  have hD : IsOpen {y : Plane×Plane | y.1∈Ω ∧ y.2∈Ω ∧ y.1≠y.2} :=
    (hΩ.preimage continuous_fst).inter ((hΩ.preimage continuous_snd).inter
      (isOpen_ne_fun continuous_fst continuous_snd))
  have hG : ∀ ξ∈closure U,∀ i j,i≠j →
      ContDiffAt ℝ 1 (canonicalGreen hΩ hΩb hgraph) (ξ i,ξ j) := by
    intro ξ hξ i j hij
    have hz : (ξ i,ξ j)∈{y : Plane×Plane | y.1∈Ω ∧ y.2∈Ω ∧ y.1≠y.2} :=
      ⟨(hUa hξ).1 i,(hUa hξ).1 j,(hUa hξ).2 i j hij⟩
    exact ((canonicalGreen_contDiffOn_one hΩ hΩb hgraph) (ξ i,ξ j) hz).contDiffAt (hD.mem_nhds hz)
  obtain ⟨P,C,hP,hC,hbranch⟩ := actual_matching_branch_on_open
    (G := fun x ξ => canonicalGreen hΩ hΩb hgraph (x,ξ)) hJ hk₀ hk hU hUc hR hG
  exact ⟨U,P,C,hU,hKU,hUa,hP,hC,hbranch⟩

end PlanarArxiv.Construction
