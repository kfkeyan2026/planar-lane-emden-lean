import LinearEulerLaplacian
import LinearTranslationDifferential

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
namespace RadialPower.ProjectedLinear
local notation "Plane" => RadialLaplacian.Plane

theorem positive_part_power_mul_self {p : ℝ} (hp : 1 < p) (z : ℝ) :
    (max z 0)^(p-1)*z = (max z 0)^p := by
  by_cases hz : 0 ≤ z
  · rw [max_eq_left hz]
    have H := Real.rpow_add_one' hz (show p-1+1 ≠ 0 by linarith)
    simpa only [sub_add_cancel] using H.symm
  · have hp0 : p ≠ 0 := by linarith
    have hpm : p-1 ≠ 0 := by linarith
    rw [max_eq_right (le_of_not_ge hz), Real.zero_rpow hpm, Real.zero_rpow hp0, zero_mul]

/-- The actual dilation derivative of a genuine nonlinear solution satisfies
the exact linearized equation, with the coupled scaling balance. -/
theorem scaled_dilation_linearized {U V : Plane → ℝ} {p α β : ℝ}
    (hp : 1 < p) (hU : ContDiff ℝ 3 U) (hV : ContDiff ℝ 1 V)
    (hPDE : ∀ x, -Laplacian.laplacian U x = (max (V x) 0)^p)
    (hbalance : α+2=p*β) (c : ℝ) (ξ : Plane) :
    ContDiff ℝ 2 (fun x => c*(α*U x+fderiv ℝ U x (x-ξ))) ∧
    ∀ x, -Laplacian.laplacian (fun y => c*(α*U y+fderiv ℝ U y (y-ξ))) x =
      p*(max (V x) 0)^(p-1)*(c*(β*V x+fderiv ℝ V x (x-ξ))) := by
  have hD := euler_derivative_contDiff hU ξ
  have hA : ContDiff ℝ 2 (fun x => α*U x) :=
    contDiff_const.mul (hU.of_le (by norm_num))
  have hS := hA.add hD
  refine ⟨contDiff_const.mul hS,?_⟩
  intro x
  have hLap : Laplacian.laplacian U = (fun y => -((max (V y) 0)^p)) := by
    funext y
    linarith [hPDE y]
  have hN : HasFDerivAt (fun y : Plane => (max (V y) 0)^p)
      ((p*(max (V x) 0)^(p-1)) • fderiv ℝ V x) x :=
    (positive_part_power_hasDerivAt hp (V x)).comp_hasFDerivAt x
      (hV.differentiable (by norm_num) x).hasFDerivAt
  have hLapD : fderiv ℝ (Laplacian.laplacian U) x =
      -((p*(max (V x) 0)^(p-1)) • fderiv ℝ V x) := by
    rw [hLap]
    exact hN.neg.fderiv
  have hscale : Laplacian.laplacian (fun y => c*(α*U y+fderiv ℝ U y (y-ξ))) x =
      c*Laplacian.laplacian (fun y => α*U y+fderiv ℝ U y (y-ξ)) x := by
    change Laplacian.laplacian (c • (fun y => α*U y+fderiv ℝ U y (y-ξ))) x = _
    exact InnerProductSpace.laplacian_smul c hS.contDiffAt
  have hsum : Laplacian.laplacian (fun y => α*U y+fderiv ℝ U y (y-ξ)) x =
      Laplacian.laplacian (fun y => α*U y) x+
        Laplacian.laplacian (fun y => fderiv ℝ U y (y-ξ)) x := by
    change Laplacian.laplacian ((fun y => α*U y)+(fun y => fderiv ℝ U y (y-ξ))) x = _
    exact hA.contDiffAt.laplacian_add hD.contDiffAt
  have halpha : Laplacian.laplacian (fun y => α*U y) x = α*Laplacian.laplacian U x := by
    change Laplacian.laplacian (α • U) x = _
    exact InnerProductSpace.laplacian_smul α (hU.of_le (by norm_num)).contDiffAt
  rw [hscale,hsum,halpha,laplacian_euler_derivative hU ξ x,hLapD]
  simp only [neg_apply,smul_apply,smul_eq_mul]
  have hpx := hPDE x
  have hhom := positive_part_power_mul_self hp (V x)
  calc
    _ = c*((α+2)*(max (V x) 0)^p+p*(max (V x) 0)^(p-1)*fderiv ℝ V x (x-ξ)) := by
      rw [←hpx]
      ring
    _ = _ := by rw [hbalance,←hhom]; ring

end RadialPower.ProjectedLinear
