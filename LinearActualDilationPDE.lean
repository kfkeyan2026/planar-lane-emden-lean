import LinearDilationDifferential
import LinearActualTranslationPDE
import DiskDirichletExistence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
namespace RadialPower.ProjectedLinear
open ProjectionCell
local notation "Plane" => RadialLaplacian.Plane

/-- The manuscript's finite-exponent dilation pair, formed from the actual
nonlinear physical cells, satisfies the true linearized system everywhere. -/
theorem actual_physical_dilations_PDE {p q s : ℝ} (a : PowerSolution p q s)
    (hp : 2 < p) (hq : 2 < q) (L : ℝ) (ξ : Plane) :
    let A := amplitudeU p q L
    let B := amplitudeV p q L
    let δ := Real.exp (-L)
    let U := fun x : Plane => (A/q)*(q+a.u (δ⁻¹*‖x-ξ‖))
    let V := fun x : Plane => (B/p)*(p+a.v (δ⁻¹*‖x-ξ‖))
    let Su := fun x : Plane => p*(DiskRadialFamily.scalingAlpha p q*U x+fderiv ℝ U x (x-ξ))
    let Sv := fun x : Plane => p*(DiskRadialFamily.scalingBeta p q*V x+fderiv ℝ V x (x-ξ))
    ContDiff ℝ 2 Su ∧ ContDiff ℝ 2 Sv ∧ ∀x : Plane,
      -Laplacian.laplacian Su x = p*(max (V x) 0)^(p-1)*Sv x ∧
      -Laplacian.laplacian Sv x = q*(max (U x) 0)^(q-1)*Su x := by
  dsimp only
  have hp1 : 1 < p := by linarith
  have hq1 : 1 < q := by linarith
  obtain ⟨hA,hB,hbalU,hbalV⟩ := actual_amplitude_balances hp1 hq1 L
  have hP := actual_physical_cell_equations a hp1 hq1 hA hB (Real.exp_pos _) ξ hbalU hbalV
  have hC := actual_physical_cells_C3 a hp hq (amplitudeU p q L) (amplitudeV p q L)
    (Real.exp_pos (-L)) ξ
  have hExp := DiskRadialFamily.scaling_exponents hp1 hq1
  have hU := scaled_dilation_linearized hp1 hC.1 (hC.2.of_le (by norm_num))
    (fun x => (hP.2.2 x).1) hExp.2.2.1 p ξ
  have hV := scaled_dilation_linearized hq1 hC.2 (hC.1.of_le (by norm_num))
    (fun x => (hP.2.2 x).2) hExp.2.2.2 p ξ
  exact ⟨hU.1,hV.1,fun x => ⟨hU.2 x,hV.2 x⟩⟩

end RadialPower.ProjectedLinear
