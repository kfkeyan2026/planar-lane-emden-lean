import CentersLocalDegreeStable
import CentersZeroLocalization

set_option autoImplicit false
noncomputable section
open Set Metric

namespace RadialPower.CenterSelection
open DifferentialGeometry.LocalDegree

/-- Compactness turns the genuine local-degree theorem into a single positive
uniform perturbation tolerance for the whole boundary. -/
theorem local_degree_uniform_stable {d : ℕ}
    {f : EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1))}
    {a : EuclideanSpace ℝ (Fin (d+1))} (hf : isolatedZero f a)
    {R : ℝ} (hR : IsolatingRadius f a R)
    (hd : euclideanLocalDegree f a hf ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ g : EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1)),
        ContinuousOn g (closedBall a R) →
        (∀ y ∈ sphere a R, ‖g y-f y‖ < δ) →
        ∃ y ∈ ball a R, g y = 0 := by
  obtain ⟨δ, hδ, hb⟩ :=
    DifferentialGeometry.Topology.exists_pos_lt_norm_of_isCompact
      (isCompact_sphere a R) (hR.continuousOn.mono sphere_subset_closedBall)
      (fun y hy => hR.nonzero y (sphere_subset_closedBall hy)
        (ne_of_mem_sphere hy hR.pos.ne'))
  exact ⟨δ, hδ, fun g hg he =>
    local_degree_stable_has_zero hf hR hd g hg
      (fun y hy => (he y hy).trans (hb y hy))⟩

/-- An arbitrarily small genuine isolating ball may be selected before the
perturbed field and its error, without any prescribed zero of that field. -/
theorem local_degree_uniform_stable_within {d : ℕ}
    {f : EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1))}
    {a : EuclideanSpace ℝ (Fin (d+1))} (hf : isolatedZero f a)
    (hd : euclideanLocalDegree f a hf ≠ 0) {Rmax : ℝ} (hmax : 0 < Rmax) :
    ∃ R δ : ℝ, IsolatingRadius f a R ∧ R ≤ Rmax ∧ 0 < δ ∧
      ∀ g : EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1)),
        ContinuousOn g (closedBall a R) →
        (∀ y ∈ sphere a R, ‖g y-f y‖ < δ) →
        ∃ y ∈ ball a R, g y = 0 := by
  let R := min hf.choose Rmax
  have hR : IsolatingRadius f a R :=
    hf.choose_spec.mono (lt_min hf.choose_spec.pos hmax) (min_le_left _ _)
  obtain ⟨δ, hδ, hstable⟩ := local_degree_uniform_stable hf hR hd
  exact ⟨R, δ, hR, min_le_right _ _, hδ, hstable⟩

theorem local_degree_eventual_zeros_and_localization {d : ℕ} {T : Type*}
    {f : EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1))}
    {a : EuclideanSpace ℝ (Fin (d+1))} (hf : isolatedZero f a)
    {R : ℝ} (hR : IsolatingRadius f a R)
    (hd : euclideanLocalDegree f a hf ≠ 0)
    (g : ℝ → T → EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1)))
    (hc : ∃ P : ℝ, ∀ p ≥ P, ∀ t, ContinuousOn (g p t) (closedBall a R))
    (he : ∀ δ > 0, ∃ P : ℝ, ∀ p ≥ P, ∀ t y, y ∈ closedBall a R →
      ‖g p t y-f y‖ < δ) :
    (∃ P : ℝ, ∀ p ≥ P, ∀ t, ∃ y ∈ ball a R, g p t y = 0) ∧
    (∀ ε > 0, ∃ P : ℝ, ∀ p ≥ P, ∀ t y, y ∈ closedBall a R →
      g p t y = 0 → ‖y-a‖ < ε) := by
  constructor
  · obtain ⟨δ, hδ, hstable⟩ := local_degree_uniform_stable hf hR hd
    obtain ⟨P₁, hP₁⟩ := hc
    obtain ⟨P₂, hP₂⟩ := he δ hδ
    refine ⟨max P₁ P₂, ?_⟩
    intro p hp t
    exact hstable (g p t) (hP₁ p (le_trans (le_max_left _ _) hp) t)
      (fun y hy => hP₂ p (le_trans (le_max_right _ _) hp) t y
        (sphere_subset_closedBall hy))
  · exact uniformly_close_zeros_localize (isCompact_closedBall a R) hR.continuousOn
      (fun y hy hz => (hR.zero_iff y hy).mp hz) he

end RadialPower.CenterSelection
