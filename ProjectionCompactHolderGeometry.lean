import ProjectionCompactC3MapBounds

set_option autoImplicit false
noncomputable section
open Set
namespace RadialPower.ProjectionBoundaryRegularity

/-- On a fixed bounded set, distance is controlled by its subunit power with
a geometry-only constant, including coincident points. -/
theorem bounded_distance_holder_bound {E : Type*} [NormedAddCommGroup E]
    {K : Set E} (hK : Bornology.IsBounded K) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ D : ℝ,1 ≤ D ∧ ∀ x ∈ K,∀ y ∈ K,dist x y ≤ D*dist x y^α := by
  obtain ⟨R,hR,hRb⟩ := hK.exists_pos_norm_le
  refine ⟨max 1 (2*R),le_max_left _ _,?_⟩
  intro x hx y hy
  have hdist : dist x y ≤ 2*R := by
    rw [dist_eq_norm]
    exact (norm_sub_le x y).trans (by linarith [hRb x hx,hRb y hy])
  by_cases hsmall : dist x y ≤ 1
  · have hpow : dist x y ≤ dist x y^α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hsmall hα hα1
    exact hpow.trans (by nlinarith [Real.rpow_nonneg (show 0 ≤ dist x y from dist_nonneg) α,le_max_left 1 (2*R)])
  · have hp : 1 ≤ dist x y^α := Real.one_le_rpow (le_of_not_ge hsmall) hα
    have hd : 0 ≤ max 1 (2*R) := by positivity
    exact (hdist.trans (le_max_right _ _)).trans (by nlinarith)

end RadialPower.ProjectionBoundaryRegularity
