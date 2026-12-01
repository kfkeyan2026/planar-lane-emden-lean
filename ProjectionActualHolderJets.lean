import ProjectionJetEvaluationBounds
import ProjectionWithinCompositionFormulas
import ProjectionCompactHolderGeometry

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Set
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual zeroth, first and second jets, with a common supremum and Holder
bound. These are derivatives of the function, not separately assigned jets. -/
def ActualC2HolderBound (α : ℝ) (S : Set E) (v : E → ℝ) (A : ℝ) : Prop :=
  ContDiffOn ℝ 2 v S ∧
    (∀ x ∈ S,‖v x‖ ≤ A ∧ ‖fderivWithin ℝ v S x‖ ≤ A ∧
      ‖iteratedFDerivWithin ℝ 2 v S x‖ ≤ A) ∧
    (∀ x ∈ S,∀ y ∈ S,‖v x-v y‖ ≤ A*dist x y^α ∧
      ‖fderivWithin ℝ v S x-fderivWithin ℝ v S y‖ ≤ A*dist x y^α ∧
      ‖iteratedFDerivWithin ℝ 2 v S x-iteratedFDerivWithin ℝ 2 v S y‖ ≤ A*dist x y^α)

theorem norm_two_plane_basis_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E [×2]→L[ℝ] F) (i j : Fin 2) :
    ‖B ![EuclideanSpace.single i 1,EuclideanSpace.single j 1]‖ ≤ ‖B‖ := by
  have h : ‖![EuclideanSpace.single i (1 : ℝ),EuclideanSpace.single j (1 : ℝ)]‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    fin_cases k <;> simp
  exact B.unit_le_opNorm h

theorem norm_two_plane_images_le (L : E →L[ℝ] E) (i j : Fin 2) :
    ‖![L (EuclideanSpace.single i 1),L (EuclideanSpace.single j 1)]‖ ≤ ‖L‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg L)]
  intro k
  fin_cases k <;> simpa using L.le_opNorm (EuclideanSpace.single _ 1)

theorem norm_two_plane_images_sub_le (L M : E →L[ℝ] E) (i j : Fin 2) :
    ‖![L (EuclideanSpace.single i 1),L (EuclideanSpace.single j 1)]-
      ![M (EuclideanSpace.single i 1),M (EuclideanSpace.single j 1)]‖ ≤ ‖L-M‖ := by
  have he : ![L (EuclideanSpace.single i 1),L (EuclideanSpace.single j 1)]-
      ![M (EuclideanSpace.single i 1),M (EuclideanSpace.single j 1)] =
      ![(L-M) (EuclideanSpace.single i 1),(L-M) (EuclideanSpace.single j 1)] := by
    ext k
    fin_cases k <;> simp
  rw [he]
  exact norm_two_plane_images_le (L-M) i j

theorem ClassicalHalfBallC2Bound.actual_bound {q r N : ℝ} {c : E} {v : E → ℝ}
    (hb : ClassicalHalfBallC2Bound q c r v N) (hN : 0 ≤ N) :
    ActualC2HolderBound (1-2/q) (Metric.closedBall c r ∩ {x : E | 0 ≤ x 1}) v (4*N) := by
  obtain ⟨hG,hB,hGH,hBH⟩ := hb.operator_bounds hN
  refine ⟨hb.1,?_,?_⟩
  · intro x hx
    have hv : ‖v x‖ ≤ N := by simpa only [Real.norm_eq_abs] using hb.2.1 x hx
    exact ⟨hv.trans (by linarith),(hG x hx).trans (by linarith),hB x hx⟩
  · intro x hx y hy
    have hp : 0 ≤ dist x y^(1-2/q) := Real.rpow_nonneg dist_nonneg _
    have hv : ‖v x-v y‖ ≤ N*dist x y^(1-2/q) := by
      simpa only [Real.norm_eq_abs] using hb.2.2.2.2.1 x hx y hy
    exact ⟨hv.trans (by gcongr; linarith),(hGH x hx y hy).trans (by gcongr; linarith),hBH x hx y hy⟩

/-- The operator formulation is exactly a bound on all genuine within jets
through order two, including their differences. -/
theorem ActualC2HolderBound.iterated_jets {α A : ℝ} {S : Set E} {v : E → ℝ}
    (hS : UniqueDiffOn ℝ S) (hb : ActualC2HolderBound α S v A) :
    (∀ x ∈ S,∀ n : ℕ,n ≤ 2 → ‖iteratedFDerivWithin ℝ n v S x‖ ≤ A) ∧
    (∀ x ∈ S,∀ y ∈ S,∀ n : ℕ,n ≤ 2 →
      ‖iteratedFDerivWithin ℝ n v S x-iteratedFDerivWithin ℝ n v S y‖ ≤ A*dist x y^α) := by
  constructor
  · intro x hx n hn
    interval_cases n
    · simpa using (hb.2.1 x hx).1
    · simpa only [norm_iteratedFDerivWithin_one v (hS x hx)] using (hb.2.1 x hx).2.1
    · exact (hb.2.1 x hx).2.2
  · intro x hx y hy n hn
    interval_cases n
    · simpa only [← dist_eq_norm,dist_iteratedFDerivWithin_zero] using (hb.2.2 x hx y hy).1
    · simpa only [← dist_eq_norm,dist_iteratedFDerivWithin_one v v (hS x hx) (hS y hy)] using (hb.2.2 x hx y hy).2.1
    · exact (hb.2.2 x hx y hy).2.2

end RadialPower.ProjectionBoundaryRegularity
