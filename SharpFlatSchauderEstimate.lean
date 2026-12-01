import SharpFlatNewtonClosedGraph

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Schauder

/-- A genuine quantitative flat Dirichlet Schauder estimate. The same literal
odd Newton integral supplies the solution, its derivatives, and its zero trace.
The constant precedes all supported Holder data. -/
theorem supported_flat_newton_schauder {α : ℝ≥0} (hα : 0<α) (hα1 : α<1)
    (S R : ℝ) (hR : 0<R) :
    ∃ C : ℝ,0<C ∧ ∀ f : FlatHolderData α S,
      ContDiffOn ℝ 2 (flatNewtonPotential f) {z : ℂ | 0≤z.im} ∧
      (∀ x ∈ flatHalfDisk R,
        |flatNewtonPotential f x|+
        ‖fderivWithin ℝ (flatNewtonPotential f) {z : ℂ | 0≤z.im} x‖+
        ‖iteratedFDerivWithin ℝ 2 (flatNewtonPotential f) {z : ℂ | 0≤z.im} x‖≤C*‖f‖) ∧
      (∀ x ∈ flatHalfDisk R,∀ y ∈ flatHalfDisk R,
        ‖iteratedFDerivWithin ℝ 2 (flatNewtonPotential f) {z : ℂ | 0≤z.im} x-
          iteratedFDerivWithin ℝ 2 (flatNewtonPotential f) {z : ℂ | 0≤z.im} y‖≤
          C*‖f‖*‖x-y‖^(α:ℝ)) ∧
      (∀ x : ℝ,flatNewtonPotential f x=0) ∧
      (∀ z : ℂ,0<z.im → -Laplacian.laplacian (flatNewtonPotential f) z=f.1 z) := by
  obtain ⟨B,hB,hbound⟩ := flatNewton_lower_jets_bound hα hα1 S R
  let T := flatNewtonHessianCLM (S:=S) hα hα1 hR
  let C := B+‖T‖+1
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro f
  refine ⟨flatNewtonPotential_contDiffOn hα hα1 f,?_,?_,?_,?_⟩
  · intro x hx
    have hh := norm_boundedHolderSpace_apply_le (T f) ⟨x,hx⟩
    have ht := T.le_opNorm f
    change ‖iteratedFDerivWithin ℝ 2 (flatNewtonPotential f) {z : ℂ | 0≤z.im} x‖≤‖T f‖ at hh
    have hb := hbound f x hx
    calc
      _ ≤ B*‖f‖+‖T‖*‖f‖ := add_le_add hb (hh.trans ht)
      _ ≤ (B+‖T‖+1)*‖f‖ := by nlinarith [norm_nonneg f]
      _ = C*‖f‖ := rfl
  · intro x hx y hy
    have hh := (boundedHolderSpace_holderWith (T f)).dist_le ⟨x,hx⟩ ⟨y,hy⟩
    change dist (iteratedFDerivWithin ℝ 2 (flatNewtonPotential f) {z : ℂ | 0≤z.im} x)
      (iteratedFDerivWithin ℝ 2 (flatNewtonPotential f) {z : ℂ | 0≤z.im} y)≤
      ‖T f‖*dist x y^(α:ℝ) at hh
    rw [dist_eq_norm,dist_eq_norm] at hh
    have ht : ‖T f‖≤C*‖f‖ := (T.le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _))
    exact hh.trans (mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x
    exact logarithmicPotential_oddReflection_axis (fun z=>f.1 z) x
  · intro z hz
    exact compact_holder_oddNewton_poisson
      (supportedHolder_hasCompactSupport (isCompact_closedBall _ _) f)
      hα hα1 (supportedHolder_holderWith f) z hz

end RadialPower.SharpSchauder
