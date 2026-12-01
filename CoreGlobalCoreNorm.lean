import CoreGlobalComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open Set Metric
open scoped Topology BigOperators

namespace RadialPower.LinearBarrier
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge

/-- The manuscript's maximum of the sums of the two open-core suprema. -/
def corePairNorm {n : ℕ} (R : ℝ) (δ : Fin n → ℝ) (ξ : Fin n → Plane)
    (u v : Plane → ℝ) : ℝ :=
  sSup (range (fun i =>
    Residual.starGauge (ball (ξ i) (R * δ i)) (fun _ => 1) u +
    Residual.starGauge (ball (ξ i) (R * δ i)) (fun _ => 1) v))

/-- Continuity supplies the bounds on the closed hole boundary from the
original open-ball suprema; no boundary norm is supplied as a hypothesis. -/
theorem corePairNorm_bounds {n : ℕ} (hn : 0 < n) {Ω : Set Plane}
    {R : ℝ} (hR : 0 < R) {δ : Fin n → ℝ} (hδ : ∀ i, 0 < δ i)
    (ξ : Fin n → Plane) {u v : Plane → ℝ}
    (hu : ContinuousOn u (closure Ω)) (hv : ContinuousOn v (closure Ω))
    (hinside : ∀ i, closedBall (ξ i) (R * δ i) ⊆ closure Ω) :
    0 ≤ corePairNorm R δ ξ u v ∧
      ∀ i, ∀ x ∈ closedBall (ξ i) (R * δ i),
        |u x| + |v x| ≤ corePairNorm R δ ξ u v := by
  let s (i : Fin n) :=
    Residual.starGauge (ball (ξ i) (R * δ i)) (fun _ => 1) u +
    Residual.starGauge (ball (ξ i) (R * δ i)) (fun _ => 1) v
  have hb := (finite_range s).bddAbove
  have hlocal (i : Fin n) :
      ∀ x ∈ closedBall (ξ i) (R * δ i), |u x| + |v x| ≤ s i := by
    have huc := hu.mono (hinside i)
    have hvc := hv.mono (hinside i)
    have hbu : BddAbove ((fun x => |u x| / (1 : ℝ)) ''
        ball (ξ i) (R * δ i)) := by
      simpa only [div_one] using
        ((isCompact_closedBall (ξ i) (R * δ i)).bddAbove_image huc.abs).mono
          (image_mono ball_subset_closedBall)
    have hbv : BddAbove ((fun x => |v x| / (1 : ℝ)) ''
        ball (ξ i) (R * δ i)) := by
      simpa only [div_one] using
        ((isCompact_closedBall (ξ i) (R * δ i)).bddAbove_image hvc.abs).mono
          (image_mono ball_subset_closedBall)
    have hopen : ∀ x ∈ ball (ξ i) (R * δ i), |u x| + |v x| ≤ s i := by
      intro x hx
      have hu' := le_csSup hbu (mem_image_of_mem (fun x => |u x| / (1 : ℝ)) hx)
      have hv' := le_csSup hbv (mem_image_of_mem (fun x => |v x| / (1 : ℝ)) hx)
      simpa only [s, Residual.starGauge, div_one] using add_le_add hu' hv'
    have he : closure (ball (ξ i) (R * δ i)) =
        closedBall (ξ i) (R * δ i) := closure_ball _ (mul_pos hR (hδ i)).ne'
    have hc := le_on_closure hopen
      (by rw [he]; exact huc.abs.add hvc.abs)
      continuous_const.continuousOn
    simpa only [he] using hc
  have hglobal (i : Fin n) (x : Plane) (hx : x ∈ closedBall (ξ i) (R * δ i)) :
      |u x| + |v x| ≤ corePairNorm R δ ξ u v :=
    (hlocal i x hx).trans (le_csSup hb (mem_range_self i))
  refine ⟨?_, hglobal⟩
  let i : Fin n := ⟨0, hn⟩
  exact (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans
    (hglobal i (ξ i) (mem_closedBall_self (mul_pos hR (hδ i)).le))

/-- The uniform coupled comparison with the exact open-core maximum of the
original two sup norms. The comparison and the core-boundary passage are both
proved internally from the displayed differential equations and tail bound. -/
theorem uniform_core_global_norm {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (n : ℕ) (hn : 0 < n) {m σ A : ℝ}
    (hσ : 0 < σ) (hm : 2 + σ < m) (hA : 0 ≤ A) :
    ∃ R₀ C P : ℝ, 1 < R₀ ∧ 0 < C ∧ 0 < P ∧
      ∀ p : ℝ, P ≤ p → ∀ (δ : Fin n → ℝ) (ξ : Fin n → Plane),
      (∀ i, 0 < δ i) →
      (∀ i, closedBall (ξ i) (R₀ * δ i) ⊆ closure Ω) →
      ∀ (u v a b q f g : Plane → ℝ),
      ContinuousOn u (closure Ω) → ContinuousOn v (closure Ω) →
      ContDiffOn ℝ 2 u Ω → ContDiffOn ℝ 2 v Ω →
      (∀ x ∈ frontier Ω, u x = 0 ∧ v x = 0) →
      (∀ x ∈ Ω, 0 ≤ a x) → (∀ x ∈ Ω, 0 ≤ b x) →
      (∀ x ∈ Ω, a x + b x ≤
        A * (∑ i, Residual.potentialBubbleTail m (δ i) (ξ i) x) + q x) →
      (∀ x ∈ Ω, q x ≤ 1 / p) →
      (∀ x ∈ Ω, -Laplacian.laplacian u x = a x * v x + f x) →
      (∀ x ∈ Ω, -Laplacian.laplacian v x = b x * u x + g x) →
      ∀ H : ℝ, 0 ≤ H →
      (∀ x ∈ Ω, |f x| + |g x| ≤ H * Residual.residualWeight σ δ ξ x) →
      Residual.starGauge Ω (fun _ => 1) u + Residual.starGauge Ω (fun _ => 1) v ≤
        C * (corePairNorm R₀ δ ξ u v + H) := by
  obtain ⟨R, C, P, hR, hC, hP, h⟩ :=
    uniform_core_global_comparison hΩ hΩb hgraph n hσ hm hA
  refine ⟨R, C, P, hR, hC, hP, ?_⟩
  intro p hp δ ξ hδ hinside u v a b q f g hu hv hu2 hv2 hz ha hb hmajor hq
    heqU heqV H hH hsource
  have hcore := corePairNorm_bounds hn (zero_lt_one.trans hR) hδ ξ hu hv hinside
  exact h p hp δ ξ hδ u v a b q f g hu hv hu2 hv2 hz ha hb hmajor hq heqU heqV
    H (corePairNorm R δ ξ u v) hH hcore.1 hsource (fun i x _ hx => hcore.2 i x hx)

end RadialPower.LinearBarrier
