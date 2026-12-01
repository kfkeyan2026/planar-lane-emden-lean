import DifferentialGeometry.Topology.LocalDegree.BallPerturbation

set_option autoImplicit false
noncomputable section
open Set Metric

namespace RadialPower.CenterSelection
open DifferentialGeometry.LocalDegree

/-- Nonzero genuine relative-homology degree forces an actual zero in the
interior; the boundary nonvanishing is the hypothesis used in that degree. -/
theorem ball_degree_nonzero_has_zero {d : ℕ}
    {a : EuclideanSpace ℝ (Fin (d + 1))} {r : ℝ} (hr : 0 < r)
    (f : C(closedBall a r, EuclideanSpace ℝ (Fin (d + 1))))
    (hf : ∀ y : closedBall a r, y.val ∈ sphere a r → f y ≠ 0)
    (hd : euclideanBallDegree hr f hf ≠ 0) :
    ∃ y : closedBall a r, y.val ∈ ball a r ∧ f y = 0 := by
  classical
  have hex : ∃ y : closedBall a r, f y = 0 := by
    by_contra h
    push Not at h
    exact hd (euclideanBallDegree_eq_zero_of_nonzero hr f hf h)
  obtain ⟨y, hy⟩ := hex
  refine ⟨y, ?_, hy⟩
  have hb : dist y.val a ≤ r := mem_closedBall.mp y.property
  apply mem_ball.mpr
  refine lt_of_le_of_ne hb ?_
  intro he
  exact hf y (mem_sphere.mpr he) hy

/-- This is an actual degree-stable zero-existence theorem, derived from
the library's relative-homology homotopy proof and compact boundary gap. -/
theorem ball_degree_stable_has_zero {d : ℕ}
    {a : EuclideanSpace ℝ (Fin (d + 1))} {r : ℝ} (hr : 0 < r)
    (f : C(closedBall a r, EuclideanSpace ℝ (Fin (d + 1))))
    (hf : ∀ y : closedBall a r, y.val ∈ sphere a r → f y ≠ 0)
    (hd : euclideanBallDegree hr f hf ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ g : C(closedBall a r, EuclideanSpace ℝ (Fin (d + 1))),
        (∀ y : closedBall a r, y.val ∈ sphere a r → ‖g y - f y‖ < δ) →
        ∃ y : closedBall a r, y.val ∈ ball a r ∧ g y = 0 := by
  obtain ⟨δ, hδ, hstable⟩ :=
    exists_pos_euclideanBallDegree_eq_of_boundary_norm_lt hr f hf
  refine ⟨δ, hδ, ?_⟩
  intro g hg
  obtain ⟨hboundary, he⟩ := hstable g hg
  exact ball_degree_nonzero_has_zero hr g hboundary (fun hz => hd (he.trans hz))

end RadialPower.CenterSelection
