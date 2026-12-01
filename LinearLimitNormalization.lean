import LinearProjectedPotentialConvergence
import RadialShootingPlanar

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.LinearInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual limiting exponential coefficients are C1 on the full plane,
including the origin, from the genuine entire planar solution. -/
theorem actual_limit_coefficients_C1 (κ:ℝ) :
    ContDiff ℝ 1 (fun x:E=>translationCoefficientU κ/translationCoefficientV κ*
      Real.exp ((globalSolution (massRatioParameter globalSolution κ)).v ‖x‖)) ∧
    ContDiff ℝ 1 (fun x:E=>translationCoefficientV κ/translationCoefficientU κ*
      Real.exp ((globalSolution (massRatioParameter globalSolution κ)).u ‖x‖)) := by
  let sol:=globalSolution (massRatioParameter globalSolution κ)
  have hu:ContDiff ℝ 1 (fun x:E=>sol.u ‖x‖) := sol.toPlanarEntire.smooth_u.of_le (by norm_num)
  have hv:ContDiff ℝ 1 (fun x:E=>sol.v ‖x‖) := sol.toPlanarEntire.smooth_v.of_le (by norm_num)
  exact ⟨contDiff_const.mul hv.exp,contDiff_const.mul hu.exp⟩

/-- Dividing by the genuine positive manuscript amplitudes reduces the
physical limiting system to the original entire linearized system. -/
theorem physical_limit_normalization {κ:ℝ} (hκ:0<κ) {U V:E→ℝ}
    (hU:ContDiff ℝ 2 U) (hV:ContDiff ℝ 2 V)
    (heU:∀x,-Laplacian.laplacian U x=translationCoefficientU κ/translationCoefficientV κ*
      Real.exp ((globalSolution (massRatioParameter globalSolution κ)).v ‖x‖)*V x)
    (heV:∀x,-Laplacian.laplacian V x=translationCoefficientV κ/translationCoefficientU κ*
      Real.exp ((globalSolution (massRatioParameter globalSolution κ)).u ‖x‖)*U x) :
    ContDiff ℝ 2 (fun x=>U x/translationCoefficientU κ) ∧
    ContDiff ℝ 2 (fun x=>V x/translationCoefficientV κ) ∧
    (∀x,-Laplacian.laplacian (fun y=>U y/translationCoefficientU κ) x=
      Real.exp ((globalSolution (massRatioParameter globalSolution κ)).v ‖x‖)*
        (V x/translationCoefficientV κ)) ∧
    (∀x,-Laplacian.laplacian (fun y=>V y/translationCoefficientV κ) x=
      Real.exp ((globalSolution (massRatioParameter globalSolution κ)).u ‖x‖)*
        (U x/translationCoefficientU κ)) := by
  have hcu:0<translationCoefficientU κ := div_pos (Real.exp_pos _) hκ
  have hcv:0<translationCoefficientV κ := Real.exp_pos _
  refine ⟨hU.div_const _,hV.div_const _,?_,?_⟩
  · intro x
    have hL:=laplacian_smul (translationCoefficientU κ)⁻¹ hU.contDiffAt (x:=x)
    change Laplacian.laplacian (fun y=>(translationCoefficientU κ)⁻¹*U y) x=
      (translationCoefficientU κ)⁻¹*Laplacian.laplacian U x at hL
    simp_rw [div_eq_mul_inv,mul_comm (U _) (translationCoefficientU κ)⁻¹]
    rw [hL,←mul_neg,heU x]
    field_simp
  · intro x
    have hL:=laplacian_smul (translationCoefficientV κ)⁻¹ hV.contDiffAt (x:=x)
    change Laplacian.laplacian (fun y=>(translationCoefficientV κ)⁻¹*V y) x=
      (translationCoefficientV κ)⁻¹*Laplacian.laplacian V x at hL
    simp_rw [div_eq_mul_inv,mul_comm (V _) (translationCoefficientV κ)⁻¹]
    rw [hL,←mul_neg,heV x]
    field_simp

theorem physical_limit_normalized_bound {κ:ℝ} (hκ:0<κ) {U V:E→ℝ} {M:ℝ}
    (hb:∀x,|U x|+|V x|≤M) :
    ∀x,|U x/translationCoefficientU κ|+|V x/translationCoefficientV κ|≤
      (1/translationCoefficientU κ+1/translationCoefficientV κ)*M := by
  have hcu:0<translationCoefficientU κ := div_pos (Real.exp_pos _) hκ
  have hcv:0<translationCoefficientV κ := Real.exp_pos _
  intro x
  rw [abs_div,abs_div,abs_of_pos hcu,abs_of_pos hcv]
  have hu:|U x|≤M := (le_add_of_nonneg_right (abs_nonneg _)).trans (hb x)
  have hv:|V x|≤M := (le_add_of_nonneg_left (abs_nonneg _)).trans (hb x)
  calc
    _ ≤ M/translationCoefficientU κ+M/translationCoefficientV κ :=
      add_le_add (div_le_div_of_nonneg_right hu hcu.le) (div_le_div_of_nonneg_right hv hcv.le)
    _ = _ := by ring

end RadialPower.LinearInverse
