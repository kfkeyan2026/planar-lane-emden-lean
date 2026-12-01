import TransportMatchedCoreBound
import TransportActualMatching
import MatchingInterval
import ProjectionParameterShift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set
open scoped Topology ContDiff
namespace RadialPower.Matching
open MatchingGreen RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open ProjectionCell Geometric
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual canonical matching branch has uniformly bounded normalized
profile transport velocities and C/p physical-cell transport on the original
domain. No shooting interval or matching-derivative bound is an input. -/
theorem actual_canonical_cell_transport_bound {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {k₀ k₁ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hsub : K ⊆ admissibleConfigurations n Ω) :
    let R := canonicalRobin hΩ hb hgraph
    let G := fun x ξ => canonicalGreen hΩ hb hgraph (x,ξ)
    ∃ (U : Set (Fin n → Plane)) (P C : ℝ),
    IsOpen U ∧ K ⊆ U ∧ closure U ⊆ admissibleConfigurations n Ω ∧
    0 < P ∧ 0 < C ∧ ∀ p κ : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ →
    ∃ (hp : 1 < p) (hq : 1 < κ*p) (z : (Fin n → Plane) → Fin n → ℝ×ℝ),
    ContDiffOn ℝ 1 z U ∧
    (∀ ξ ∈ U, ContDiffAt ℝ 1 z ξ ∧ matchingSystem p κ R G ξ (z ξ)=0 ∧
      ‖z ξ-leadingConfiguration κ R G ξ‖ < 1 ∧
      ∀ y : Fin n → ℝ×ℝ, ‖y-leadingConfiguration κ R G ξ‖ ≤ 1 →
        matchingSystem p κ R G ξ y=0 → y=z ξ) ∧
    ∀ ξ ∈ K, ∀ j : Fin n, ∀ v : Fin n → Plane, ‖v‖ ≤ 1 → ∀ x ∈ Ω,
    let D := matchedProfileTransportVelocity p κ hp hq z ξ j v x
    |D.1|+|D.2| ≤ C ∧
    |deriv (fun t : ℝ => matchedCellU p κ hp hq (ξ+t • v) (z (ξ+t • v)) j
      (x+t • v j)) 0|+
    |deriv (fun t : ℝ => matchedCellV p κ hp hq (ξ+t • v) (z (ξ+t • v)) j
      (x+t • v j)) 0| ≤ C/p := by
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

  obtain ⟨U,P₀,M,hU,hKU,hUc,hP₀,hM,hbranch⟩ :=
    actual_differentiated_matching hΩ hb hgraph hk₀ hk hK hsub
  obtain ⟨m,l,u,hm,hJ⟩ := matching_parameter_interval_exists hk₀ hk
  obtain ⟨R₀,_hR₀,hRbound⟩ := hb.exists_pos_norm_le
  obtain ⟨P₁,C,hP₁,hC,hbound⟩ := uniform_matched_core_transport_bound
    (R := 2*R₀) hJ hk₀ hk hm (show 0 ≤ A+1 by positivity) hM.le
  obtain ⟨P₂,_hP₂,hshift⟩ := hJ.uniform_shift hk₀ hk (show 0 ≤ A+1 by positivity)
  refine ⟨U,max P₀ (max P₁ P₂),C,hU,hKU,hUc,
    hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ hpP hκ
  have hp₀ := (le_max_left P₀ (max P₁ P₂)).trans hpP
  have hpR := (le_max_right P₀ (max P₁ P₂)).trans hpP
  have hp₁ := (le_max_left P₁ P₂).trans hpR
  have hp₂ := (le_max_right P₁ P₂).trans hpR
  obtain ⟨hp,hq,z,hzOn,hz,hvel⟩ := hbranch p κ hp₀ hκ
  refine ⟨hp,hq,z,hzOn,hz,?_⟩
  intro ξ hξ j v hv x hx
  have hznorm : ‖z ξ‖ ≤ A+1 := by
    have heq : z ξ=(z ξ-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
      (fun x ξ => canonicalGreen hΩ hb hgraph (x,ξ)) ξ)+
      leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
      (fun x ξ => canonicalGreen hΩ hb hgraph (x,ξ)) ξ := by abel
    rw [heq]
    exact (norm_add_le _ _).trans (by
      have ht := (hz ξ (hKU hξ)).2.2.1
      have hL := (hlead κ hκ ξ hξ).1
      linarith)
  have hell : |(z ξ j).1| ≤ A+1 :=
    (norm_fst_le (z ξ j)).trans ((norm_le_pi_norm (z ξ) j).trans hznorm)
  have ht : |(z ξ j).2| ≤ A+1 :=
    (norm_snd_le (z ξ j)).trans ((norm_le_pi_norm (z ξ) j).trans hznorm)
  have hs : physicalMatchingS p κ z j ξ ∈ Icc l u := hshift p κ (z ξ j).2 hp₂ hκ ht
  have hxR : ‖x-ξ j‖ ≤ 2*R₀ := (norm_sub_le _ _).trans
    (by linarith [hRbound x hx,hRbound (ξ j) ((hsub hξ).1 j)])
  exact hbound p hp₁ κ hκ hp hq n z ξ
    ((hz ξ (hKU hξ)).1.differentiableAt (by norm_num)) j hell hs
    (hvel ξ hξ j) v hv x hxR

end RadialPower.Matching
