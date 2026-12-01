import GeometricGreenBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Metric
open scoped Topology ContDiff
namespace RadialPower.Geometric
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The true Euclidean gradient and the true Frechet derivative have exactly
the same norm; derivative bounds below therefore have the paper's gradient meaning. -/
theorem geometric_gradient_norm_eq (f : V → ℝ) (x : V) :
    ‖gradient f x‖ = ‖fderiv ℝ f x‖ :=
  (InnerProductSpace.toDual ℝ V).symm.norm_map _

/-- A common constant gives actual spatial C1, actual derivative bounds, and
centered Lipschitz bounds for H and every nonsingular G interaction. -/
theorem canonical_green_uniform_centered_bounds {n : ℕ} {Ω : Set V}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {K : Set (Fin n → V)} (hK : IsCompact K) {ρ : ℝ} (hρ : 0<ρ)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃ C : ℝ, 0<C ∧ ∀ ξ ∈ K, ∀ i : Fin n, ∀ x ∈ closedBall (ξ i) (3*ρ),
      (ContDiffAt ℝ 1 (fun y => regularPartJoint hΩ hΩb hgraph (y,ξ i)) x ∧
        |regularPartJoint hΩ hΩb hgraph (x,ξ i)| ≤ C ∧
        ‖fderiv ℝ (fun y => regularPartJoint hΩ hΩb hgraph (y,ξ i)) x‖ ≤ C ∧
        |regularPartJoint hΩ hΩb hgraph (x,ξ i)-canonicalRobin hΩ hΩb hgraph (ξ i)| ≤ C*‖x-ξ i‖) ∧
      ∀ j : Fin n, i≠j →
        ContDiffAt ℝ 1 (fun y => canonicalGreen hΩ hΩb hgraph (y,ξ j)) x ∧
        |canonicalGreen hΩ hΩb hgraph (x,ξ j)| ≤ C ∧
        ‖fderiv ℝ (fun y => canonicalGreen hΩ hΩb hgraph (y,ξ j)) x‖ ≤ C ∧
        |canonicalGreen hΩ hΩb hgraph (x,ξ j)-canonicalGreen hΩ hΩb hgraph (ξ i,ξ j)| ≤ C*‖x-ξ i‖ := by
  obtain ⟨C,hC,hb⟩ := canonical_interactions_uniform_C1 hΩ hΩb hgraph hK hρ hinside hsep
  have hdiff : ∀ ξ ∈ K, ∀ i j : Fin n, ∀ x ∈ closedBall (ξ i) (3*ρ),
      |localInteractionKernel hΩ hΩb hgraph i j (x,ξ j)-
        localInteractionKernel hΩ hΩb hgraph i j (ξ i,ξ j)| ≤ C*‖x-ξ i‖ := by
    intro ξ hξ i j x hx
    have hi : ξ i ∈ closedBall (ξ i) (3*ρ) := mem_closedBall_self (by positivity)
    have ht := (convex_closedBall (ξ i) (3*ρ)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun y hy => (hb ξ hξ i j y hy).1.differentiableAt (by norm_num))
      (fun y hy => (hb ξ hξ i j y hy).2.2) hi hx
    simpa only [Real.norm_eq_abs] using ht
  refine ⟨C,hC,?_⟩
  intro ξ hξ i x hx
  constructor
  · have hs := hb ξ hξ i i x hx
    have hl := hdiff ξ hξ i i x hx
    simp only [localInteractionKernel] at hs hl
    exact ⟨hs.1,hs.2.1,hs.2.2,hl⟩
  · intro j hij
    have hs := hb ξ hξ i j x hx
    have hl := hdiff ξ hξ i j x hx
    simp only [localInteractionKernel,if_neg hij] at hs hl
    exact ⟨hs.1,hs.2.1,hs.2.2,hl⟩

end RadialPower.Geometric
