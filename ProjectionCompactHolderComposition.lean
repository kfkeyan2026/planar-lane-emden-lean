import ProjectionHolderCompositionEstimate

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Set
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A fixed genuine C3 map transfers actual C2 Holder estimates on a compact
set, with a constant selected before the function and its bound. -/
theorem compact_C3_actual_holder_comp {S T : Set E} (hSc : IsCompact S)
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {g : E → E} (hg : ContDiff ℝ 3 g) (hmap : MapsTo g S T)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ,0 < C ∧ ∀ (v : E → ℝ) (A : ℝ),0 ≤ A → ActualC2HolderBound α T v A →
      ActualC2HolderBound α S (v ∘ g) (C*A) := by
  obtain ⟨D,hD,hDb,hD0,hD1,hD2⟩ := compact_C3_map_jet_bounds hg hSc
  obtain ⟨B,hE,hEb⟩ := bounded_distance_holder_bound hSc.isBounded hα hα1
  have hD0' : 0 ≤ D := by linarith
  have hE0 : 0 ≤ B := by linarith
  have hgh : ∀ x ∈ S,∀ y ∈ S,
      ‖fderiv ℝ g x-fderiv ℝ g y‖ ≤ (D*B)*dist x y^α ∧
      ‖iteratedFDeriv ℝ 2 g x-iteratedFDeriv ℝ 2 g y‖ ≤ (D*B)*dist x y^α := by
    intro x hx y hy
    have he := mul_le_mul_of_nonneg_left (hEb x hx y hy) hD0'
    simpa only [mul_assoc] using And.intro ((hD1 x hx y hy).trans he) ((hD2 x hx y hy).trans he)
  have hdist : ∀ x ∈ S,∀ y ∈ S,dist (g x) (g y)^α ≤ D^α*dist x y^α := by
    intro x hx y hy
    have hl : dist (g x) (g y) ≤ D*dist x y := by simpa only [dist_eq_norm] using hD0 x hx y hy
    exact (Real.rpow_le_rpow dist_nonneg hl hα).trans_eq (Real.mul_rpow hD0' dist_nonneg)
  exact actual_C2_holder_comp_of_bounds hS hT (hg.of_le (by norm_num)) hmap
    hD0' (Real.rpow_nonneg hD0' _) (mul_nonneg hD0' hE0) hDb hgh hdist

end RadialPower.ProjectionBoundaryRegularity
