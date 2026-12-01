import ProjectionGraphDifferentiatedForcing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff
namespace RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem graphCoefficientField_contDiff {n : WithTop ℕ∞} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (n+1) χ) : ContDiff ℝ n (graphCoefficientField χ) := by
  have hd : ContDiff ℝ n (fun x : E => deriv χ (x 0)) := hχ.deriv'.comp (by fun_prop)
  exact (contDiff_const.sub (hd.smul contDiff_const)).add ((hd.pow 2).smul contDiff_const)

/-- A compact finite-C2 graph supplies an actual global bound for its real
tangential coefficient derivative. The constant precedes all points. -/
theorem compact_C2_graph_partial_bound {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : E,
      ‖(fderiv ℝ (graphCoefficientField χ) x) (EuclideanSpace.single 0 1)‖ ≤ D := by
  have hd : ContDiff ℝ 1 (deriv χ) := hχ.deriv'
  obtain ⟨K,hK⟩ := hd.continuous.bounded_above_of_compact_support hc.deriv
  obtain ⟨L,hL⟩ := hd.continuous_deriv_one.bounded_above_of_compact_support hc.deriv.deriv
  let K' := max K 0
  let L' := max L 0
  have hK0 : 0 ≤ K' := le_max_right _ _
  have hL0 : 0 ≤ L' := le_max_right _ _
  have hkb (t : ℝ) : |deriv χ t| ≤ K' := by
    have h : |deriv χ t| ≤ K := by simpa only [Real.norm_eq_abs] using hK t
    exact h.trans (le_max_left _ _)
  have hlb (t : ℝ) : |deriv (deriv χ) t| ≤ L' := by
    have h : |deriv (deriv χ) t| ≤ L := by simpa only [Real.norm_eq_abs] using hL t
    exact h.trans (le_max_left _ _)
  refine ⟨L'*‖coefficientCross‖+2*K'*L'*‖coefficientVertical‖,by positivity,?_⟩
  intro x
  rw [graphCoefficientField_partial_zero hχ]
  calc
    _ ≤ ‖-(deriv (deriv χ) (x 0)) • coefficientCross‖+
        ‖(2*deriv χ (x 0)*deriv (deriv χ) (x 0)) • coefficientVertical‖ := norm_add_le _ _
    _ = |deriv (deriv χ) (x 0)| * ‖coefficientCross‖+
        2 * |deriv χ (x 0)| * |deriv (deriv χ) (x 0)| * ‖coefficientVertical‖ := by
      simp [norm_smul,Real.norm_eq_abs]
    _ ≤ _ := by
      gcongr
      · exact hlb (x 0)
      · exact hkb (x 0)
      · exact hlb (x 0)

end RadialPower.ProjectionBoundaryRegularity
