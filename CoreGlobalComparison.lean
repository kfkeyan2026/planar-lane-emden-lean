import LinearBarrierAbsorption
import LinearClassicalOuterControl

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open Set Metric
open scoped Topology BigOperators

namespace RadialPower.LinearBarrier
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge

/-- The actual power-tail majorant determines a fixed core radius and a later
parameter threshold. The true torsion/radial barrier and the coupled maximum
comparison are constructed internally. The conclusion uses the original sum
of the two suprema, including the harmless factor two. -/
theorem uniform_core_global_comparison {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (n : ℕ) {m σ A : ℝ} (hσ : 0 < σ) (hm : 2 + σ < m) (hA : 0 ≤ A) :
    ∃ R₀ C P : ℝ, 1 < R₀ ∧ 0 < C ∧ 0 < P ∧
      ∀ p : ℝ, P ≤ p → ∀ (δ : Fin n → ℝ) (ξ : Fin n → Plane),
      (∀ i, 0 < δ i) → ∀ (u v a b q f g : Plane → ℝ),
      ContinuousOn u (closure Ω) → ContinuousOn v (closure Ω) →
      ContDiffOn ℝ 2 u Ω → ContDiffOn ℝ 2 v Ω →
      (∀ x ∈ frontier Ω, u x = 0 ∧ v x = 0) →
      (∀ x ∈ Ω, 0 ≤ a x) → (∀ x ∈ Ω, 0 ≤ b x) →
      (∀ x ∈ Ω, a x + b x ≤
        A * (∑ i, Residual.potentialBubbleTail m (δ i) (ξ i) x) + q x) →
      (∀ x ∈ Ω, q x ≤ 1 / p) →
      (∀ x ∈ Ω, -Laplacian.laplacian u x = a x * v x + f x) →
      (∀ x ∈ Ω, -Laplacian.laplacian v x = b x * u x + g x) →
      ∀ H M : ℝ, 0 ≤ H → 0 ≤ M →
      (∀ x ∈ Ω, |f x| + |g x| ≤ H * Residual.residualWeight σ δ ξ x) →
      (∀ i, ∀ x ∈ closure Ω, x ∈ closedBall (ξ i) (R₀ * δ i) →
        |u x| + |v x| ≤ M) →
      Residual.starGauge Ω (fun _ => 1) u +
        Residual.starGauge Ω (fun _ => 1) v ≤ C * (M + H) := by
  obtain ⟨w, R, U, c, P, hR, hU, hc, hP, hw, _, _, hbar⟩ :=
    uniform_barrier_from_power_majorant hΩ hΩb hgraph n hσ hm hA
  refine ⟨R + 1, 2 * (1 + U) * (1 + 1 / c), P, by linarith,
    by positivity, hP, ?_⟩
  intro p hp δ ξ hδ u v a b q f g hu hv hu2 hv2 hz ha hb hmajor hq
    heqU heqV H M hH hM hsource hcore
  have hbar' := hbar p hp δ ξ hδ (fun x => a x + b x) q
    (fun x hx => add_nonneg (ha x hx) (hb x hx)) hmajor hq
  have hcore' : ∀ i, ∀ x ∈ closure Ω,
      x ∈ closedBall (ξ i) (R * δ i) → |u x| + |v x| ≤ M := by
    intro i x hx hxi
    exact hcore i x hx (closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right (by linarith : R ≤ R + 1) (hδ i).le) hxi)
  have hpoint := classical_outer_control hΩ hΩb hu hv
    (fun x hx => hu2.contDiffAt (hΩ.mem_nhds hx))
    (fun x hx => hv2.contDiffAt (hΩ.mem_nhds hx)) hz hw.continuousOn
    (zero_lt_one.trans_le hR) hU.le hc hH hM hδ ξ ha hb heqU heqV
    hsource hcore' hbar'
  have hn : 0 ≤ (1 + U) * (M + H / c) := by positivity
  have hg := Residual.paired_starGauge_bound (Ω := Ω) (w := fun _ => 1)
    hn (fun _ _ => zero_lt_one) (fun x hx => by simpa using hpoint x hx)
  have hbudget : M + H / c ≤ (1 + 1 / c) * (M + H) := by
    have he : (1 + 1 / c) * (M + H) = M + H / c + H + M / c := by ring
    rw [he]
    exact (le_add_of_nonneg_right hH).trans
      (le_add_of_nonneg_right (div_nonneg hM hc.le))
  calc
    _ ≤ 2 * ((1 + U) * (M + H / c)) := hg.2.2
    _ ≤ 2 * ((1 + U) * ((1 + 1 / c) * (M + H))) := by
      gcongr
    _ = _ := by ring

end RadialPower.LinearBarrier
