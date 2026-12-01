import SharpOddDiskClosedGraph

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Schauder

/-- The actual fixed-disk Dirichlet operator gains two Holder derivatives on
an inner closed half-disk. The single constant precedes every forcing, and
every jet is the true within-derivative of the chosen weak solution. -/
theorem supported_odd_disk_schauder {α : ℝ≥0} (hα : 0<α) (hα1 : α<1)
    (S R r : ℝ) (hR : 0<R) (hr : 0<r) (hrR : r<R) :
    ∃ C : ℝ,0<C ∧ ∀ f : FlatHolderData α S,
      (∀ x∈flatHalfDisk r,
        |oddDiskComplexPotential hα hα1 hR f x|+
        ‖fderivWithin ℝ (oddDiskComplexPotential hα hα1 hR f) {z : ℂ | 0≤z.im} x‖+
        ‖iteratedFDerivWithin ℝ 2 (oddDiskComplexPotential hα hα1 hR f) {z : ℂ | 0≤z.im} x‖≤C*‖f‖) ∧
      (∀ x∈flatHalfDisk r,∀ y∈flatHalfDisk r,
        ‖iteratedFDerivWithin ℝ 2 (oddDiskComplexPotential hα hα1 hR f) {z : ℂ | 0≤z.im} x-
          iteratedFDerivWithin ℝ 2 (oddDiskComplexPotential hα hα1 hR f) {z : ℂ | 0≤z.im} y‖≤
          C*‖f‖*‖x-y‖^(α:ℝ)) := by
  let T := oddDiskHessianCLM (S:=S) hα hα1 hR hr hrR
  let B := oddDiskDirichletConstant hα hα1 S R hR
  have hB : 0<B := oddDiskDirichletConstant_pos hα hα1 S R hR
  let C := B+‖T‖+1
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro f
  constructor
  · intro x hx
    have hh := norm_boundedHolderSpace_apply_le (T f) ⟨x,hx⟩
    have ht := T.le_opNorm f
    change ‖iteratedFDerivWithin ℝ 2 (oddDiskComplexPotential hα hα1 hR f)
      {z : ℂ | 0≤z.im} x‖≤‖T f‖ at hh
    have hb := oddDisk_lower_jets_bound hα hα1 hR hrR f x hx
    calc
      _ ≤ B*‖f‖+‖T‖*‖f‖ := add_le_add hb (hh.trans ht)
      _ ≤ (B+‖T‖+1)*‖f‖ := by nlinarith [norm_nonneg f]
      _ = C*‖f‖ := rfl
  · intro x hx y hy
    have hh := (boundedHolderSpace_holderWith (T f)).dist_le ⟨x,hx⟩ ⟨y,hy⟩
    change dist (iteratedFDerivWithin ℝ 2 (oddDiskComplexPotential hα hα1 hR f) {z : ℂ | 0≤z.im} x)
      (iteratedFDerivWithin ℝ 2 (oddDiskComplexPotential hα hα1 hR f) {z : ℂ | 0≤z.im} y)≤
      ‖T f‖*dist x y^(α:ℝ) at hh
    rw [dist_eq_norm,dist_eq_norm] at hh
    have ht : ‖T f‖≤C*‖f‖ := (T.le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _))
    exact hh.trans (mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg (norm_nonneg _) _))

end RadialPower.SharpSchauder
