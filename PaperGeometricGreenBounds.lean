import GeometricCompactSlice
import PaperConstructionMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open scoped NNReal
open Set Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Geometric RadialPower.MatchingGreen
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {n : ℕ} {Ω : Set V}

/-- The self-interaction uses the regular part; all other interactions use
the actual Green function. This is only a finite-index bookkeeping device. -/
def localInteractionKernel (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x) (i j : Fin n) : V × V → ℝ := by
  classical
  exact if i=j then regularPartJoint hΩ hΩb hgraph else canonicalGreen hΩ hΩb hgraph

theorem localInteractionKernel_contDiffAt
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {ρ : ℝ} (hρ : 0<ρ) (ξ : Fin n → V)
    (hinside : ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ i j, i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (i j : Fin n) {x : V} (hx : x ∈ closedBall (ξ i) (3*ρ)) :
    ContDiffAt ℝ 1 (localInteractionKernel hΩ hΩb hgraph i j) (x,ξ j) := by
  have hx4 : x ∈ ball (ξ i) (4*ρ) := by
    have ht := mem_closedBall.mp hx
    apply mem_ball.mpr
    linarith
  have hxΩ := hinside i hx4
  have hj4 : ξ j ∈ ball (ξ j) (4*ρ) := mem_ball_self (by positivity)
  have hjΩ := hinside j hj4
  classical
  by_cases hij : i=j
  · simp only [localInteractionKernel,if_pos hij]
    exact ((regularPartJoint_contDiffOn_one hΩ hΩb hgraph) (x,ξ j) ⟨hxΩ,hjΩ⟩).contDiffAt
      ((hΩ.prod hΩ).mem_nhds ⟨hxΩ,hjΩ⟩)
  · have hne : x≠ξ j := by
      intro he
      exact Set.disjoint_left.mp (hsep i j hij) hx4 (he ▸ hj4)
    have hopen : IsOpen {z : V × V | z.1∈Ω ∧ z.2∈Ω ∧ z.1≠z.2} :=
      (hΩ.preimage continuous_fst).inter ((hΩ.preimage continuous_snd).inter
        (isOpen_ne_fun continuous_fst continuous_snd))
    simp only [localInteractionKernel,if_neg hij]
    exact ((canonicalGreen_contDiffOn_one hΩ hΩb hgraph) (x,ξ j) ⟨hxΩ,hjΩ,hne⟩).contDiffAt
      (hopen.mem_nhds ⟨hxΩ,hjΩ,hne⟩)

/-- One common constant controls the genuine spatial C1 norms of every
canonical interaction for a compact configuration family. The only geometric
inputs are the original contained and pairwise disjoint open balls. -/
theorem canonical_interactions_uniform_C1
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {K : Set (Fin n → V)} (hK : IsCompact K) {ρ : ℝ} (hρ : 0<ρ)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃ C : ℝ, 0<C ∧ ∀ ξ ∈ K, ∀ i j : Fin n, ∀ x ∈ closedBall (ξ i) (3*ρ),
      ContDiffAt ℝ 1 (fun y => localInteractionKernel hΩ hΩb hgraph i j (y,ξ j)) x ∧
      |localInteractionKernel hΩ hΩb hgraph i j (x,ξ j)| ≤ C ∧
      ‖fderiv ℝ (fun y => localInteractionKernel hΩ hΩb hgraph i j (y,ξ j)) x‖ ≤ C := by
  classical
  have hpair : ∀ i j : Fin n, ∃ C : ℝ, 0<C ∧ ∀ ξ ∈ K,
      ∀ x ∈ closedBall (ξ i) (3*ρ),
      ContDiffAt ℝ 1 (fun y => localInteractionKernel hΩ hΩb hgraph i j (y,ξ j)) x ∧
      |localInteractionKernel hΩ hΩb hgraph i j (x,ξ j)| ≤ C ∧
      ‖fderiv ℝ (fun y => localInteractionKernel hΩ hΩb hgraph i j (y,ξ j)) x‖ ≤ C := by
    intro i j
    let T : (Fin n → V) × V → V × V := fun z => (z.1 i+z.2,z.1 j)
    have hT : Continuous T :=
      (((continuous_apply i).comp continuous_fst).add continuous_snd).prodMk
        ((continuous_apply j).comp continuous_fst)
    have hc : IsCompact (T '' (K ×ˢ closedBall (0:V) (3*ρ))) :=
      (hK.prod (isCompact_closedBall (0:V) (3*ρ))).image hT
    have hF : ∀ z ∈ T '' (K ×ˢ closedBall (0:V) (3*ρ)),
        ContDiffAt ℝ 1 (localInteractionKernel hΩ hΩb hgraph i j) z := by
      rintro _ ⟨⟨ξ,y⟩,⟨hξ,hy⟩,rfl⟩
      apply localInteractionKernel_contDiffAt hΩ hΩb hgraph hρ ξ (hinside ξ hξ) (hsep ξ hξ) i j
      simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hy
    obtain ⟨C,hC,hb⟩ := compact_joint_C1_spatial_bound hc hF
    refine ⟨C,hC,?_⟩
    intro ξ hξ x hx
    apply hb (x,ξ j)
    refine ⟨(ξ,x-ξ i),⟨hξ,?_⟩,?_⟩
    · simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hx
    · dsimp [T]
      congr 1
      abel
  choose C hC hb using hpair
  refine ⟨1+∑ i,∑ j,C i j,
    add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => (hC i j).le))),?_⟩
  intro ξ hξ i j x hx
  have hle : C i j ≤ 1+∑ a,∑ b,C a b := by
    have h1 : C i j ≤ ∑ b,C i b :=
      Finset.single_le_sum (fun b _ => (hC i b).le) (Finset.mem_univ j)
    have h2 : (∑ b,C i b) ≤ ∑ a,∑ b,C a b :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => (hC a b).le)) (Finset.mem_univ i)
    linarith
  obtain ⟨hcx,hv,hd⟩ := hb i j ξ hξ x hx
  exact ⟨hcx,hv.trans hle,hd.trans hle⟩

end PlanarArxiv.Construction
