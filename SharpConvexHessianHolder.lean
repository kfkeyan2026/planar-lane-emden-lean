import ProjectionActualHolderJets
import Mathlib.Analysis.Calculus.MeanValue

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

open Set

namespace RadialPower.SharpSchauder

open ProjectionBoundaryRegularity

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- On a bounded convex unique-differentiability set, a uniform bound on
the genuine jets through order two and a Hölder bound on the Hessian
give a common Hölder bound on all three jets. -/
theorem convex_actual_holder_of_hessian
    {α N : ℝ} {K : Set E} {u : E → ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hK : Bornology.IsBounded K) (hconv : Convex ℝ K)
    (hUD : UniqueDiffOn ℝ K) (hN : 0 ≤ N)
    (hC : ContDiffOn ℝ 2 u K)
    (hb : ∀ x ∈ K, ∀ n : ℕ, n ≤ 2 →
      ‖iteratedFDerivWithin ℝ n u K x‖ ≤ N)
    (hH : ∀ x ∈ K, ∀ y ∈ K,
      ‖iteratedFDerivWithin ℝ 2 u K x -
        iteratedFDerivWithin ℝ 2 u K y‖ ≤ N * dist x y ^ α) :
    ∃ A : ℝ, 0 < A ∧ ActualC2HolderBound α K u A := by
  obtain ⟨D, hD, hdist⟩ :=
    bounded_distance_holder_bound hK hα hα1
  let A : ℝ := (N + 1) * D
  have hDpos : 0 < D := by linarith
  have hApos : 0 < A := by
    dsimp [A]
    exact mul_pos (by linarith) hDpos
  have hND : N * D ≤ A := by
    dsimp [A]
    nlinarith
  have hNA : N ≤ A := by
    have : N ≤ N * D := by nlinarith
    exact this.trans hND
  have hB0 : ∀ x ∈ K, ‖u x‖ ≤ N := by
    intro x hx
    simpa using hb x hx 0 (by norm_num)
  have hB1 : ∀ x ∈ K, ‖fderivWithin ℝ u K x‖ ≤ N := by
    intro x hx
    simpa only [norm_iteratedFDerivWithin_one u (hUD x hx)] using
      hb x hx 1 (by norm_num)
  have hLip0 : ∀ x ∈ K, ∀ y ∈ K,
      ‖u x - u y‖ ≤ N * dist x y := by
    intro x hx y hy
    simpa only [dist_eq_norm] using
      hconv.norm_image_sub_le_of_norm_fderivWithin_le
        (hC.differentiableOn (by norm_num)) hB1 hy hx
  have hDiff1 :
      DifferentiableOn ℝ (iteratedFDerivWithin ℝ 1 u K) K :=
    hC.differentiableOn_iteratedFDerivWithin (by norm_num) hUD
  have hBderiv1 : ∀ x ∈ K,
      ‖fderivWithin ℝ (iteratedFDerivWithin ℝ 1 u K) K x‖ ≤ N := by
    intro x hx
    rw [norm_fderivWithin_iteratedFDerivWithin]
    exact hb x hx 2 (by norm_num)
  have hLip1 : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderivWithin ℝ u K x - fderivWithin ℝ u K y‖ ≤
        N * dist x y := by
    intro x hx y hy
    have h :=
      hconv.norm_image_sub_le_of_norm_fderivWithin_le
        hDiff1 hBderiv1 hy hx
    simpa only [← dist_eq_norm,
      dist_iteratedFDerivWithin_one u u (hUD x hx) (hUD y hy)] using h
  have hUpgrade : ∀ x ∈ K, ∀ y ∈ K,
      N * dist x y ≤ A * dist x y ^ α := by
    intro x hx y hy
    calc
      N * dist x y ≤ N * (D * dist x y ^ α) :=
        mul_le_mul_of_nonneg_left (hdist x hx y hy) hN
      _ = (N * D) * dist x y ^ α := by ring
      _ ≤ A * dist x y ^ α :=
        mul_le_mul_of_nonneg_right hND
          (Real.rpow_nonneg dist_nonneg α)
  refine ⟨A, hApos, hC, ?_, ?_⟩
  · intro x hx
    exact ⟨(hB0 x hx).trans hNA,
      (hB1 x hx).trans hNA,
      (hb x hx 2 (by norm_num)).trans hNA⟩
  · intro x hx y hy
    refine ⟨(hLip0 x hx y hy).trans (hUpgrade x hx y hy),
      (hLip1 x hx y hy).trans (hUpgrade x hx y hy), ?_⟩
    exact (hH x hx y hy).trans
      (mul_le_mul_of_nonneg_right hNA
        (Real.rpow_nonneg dist_nonneg α))

end RadialPower.SharpSchauder
