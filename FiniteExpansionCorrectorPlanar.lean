import FiniteExpansionCorrectorBounds
import RadialC2FromSmoothSource

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

theorem firstCorrector_planar_source_C1 {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    let L := firstCorrector sol hs κ
    ContDiff ℝ 1 (fun x : RadialLaplacian.Plane =>
      correctorForcingX sol ‖x‖-Real.exp (sol.v ‖x‖)*L.Y ‖x‖) ∧
    ContDiff ℝ 1 (fun x : RadialLaplacian.Plane =>
      correctorForcingY sol κ ‖x‖-Real.exp (sol.u ‖x‖)*L.X ‖x‖) := by
  let L := firstCorrector sol hs κ
  have hu : ContDiff ℝ 1 (fun x : RadialLaplacian.Plane => sol.u ‖x‖) :=
    radial_contDiff_one sol.equation_u.continuous_slope sol.equation_u.derivative sol.initial_du
  have hv : ContDiff ℝ 1 (fun x : RadialLaplacian.Plane => sol.v ‖x‖) :=
    radial_contDiff_one sol.equation_v.continuous_slope sol.equation_v.derivative sol.initial_dv
  have hX : ContDiff ℝ 1 (fun x : RadialLaplacian.Plane => L.X ‖x‖) :=
    radial_contDiff_one L.equation_X.continuous_slope L.equation_X.derivative L.initial_dX
  have hY : ContDiff ℝ 1 (fun x : RadialLaplacian.Plane => L.Y ‖x‖) :=
    radial_contDiff_one L.equation_Y.continuous_slope L.equation_Y.derivative L.initial_dY
  exact ⟨((hv.exp.mul (hv.pow 2)).div_const 2).sub (hv.exp.mul hY),
    ((hu.exp.mul (hu.pow 2)).div_const (2*κ)).sub (hu.exp.mul hX)⟩

/-- The constructed first corrector is genuinely C2 on the Euclidean plane,
including the origin, and satisfies the original Laplacian equations. -/
theorem firstCorrector_planar_equations {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (κ : ℝ) :
    let L := firstCorrector sol hs κ
    ContDiff ℝ 2 (fun x : RadialLaplacian.Plane => L.X ‖x‖) ∧
    ContDiff ℝ 2 (fun x : RadialLaplacian.Plane => L.Y ‖x‖) ∧
    (∀ x : RadialLaplacian.Plane,
      -Laplacian.laplacian (fun y : RadialLaplacian.Plane => L.X ‖y‖) x=
        Real.exp (sol.v ‖x‖)*(L.Y ‖x‖-sol.v ‖x‖^2/2) ∧
      -Laplacian.laplacian (fun y : RadialLaplacian.Plane => L.Y ‖y‖) x=
        Real.exp (sol.u ‖x‖)*(L.X ‖x‖-sol.u ‖x‖^2/(2*κ))) ∧
    L.X 0=0 ∧ L.Y 0=0 ∧ deriv L.X 0=0 ∧ deriv L.Y 0=0 := by
  let L := firstCorrector sol hs κ
  have hf := firstCorrector_planar_source_C1 sol hs κ
  refine ⟨L.equation_X.radial_contDiff_two_of_source_C1 L.initial_dX hf.1,
    L.equation_Y.radial_contDiff_two_of_source_C1 L.initial_dY hf.2,?_,
    L.initial_X,L.initial_Y,?_,?_⟩
  · intro x
    have hX := L.equation_X.radial_laplacian_of_source_C1 L.initial_dX hf.1 x
    have hY := L.equation_Y.radial_laplacian_of_source_C1 L.initial_dY hf.2 x
    constructor
    · rw [hX]; dsimp [correctorForcingX]; ring
    · rw [hY]; dsimp [correctorForcingY]; ring
  · rw [←L.equation_X.slope_eq_deriv le_rfl,L.initial_dX]
  · rw [←L.equation_Y.slope_eq_deriv le_rfl,L.initial_dY]

end RadialShooting

#print axioms RadialShooting.firstCorrector_planar_source_C1
#print axioms RadialShooting.firstCorrector_planar_equations
