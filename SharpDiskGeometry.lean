import ProjectionClassicalGlobalGluing
import Mathlib.Tactic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set Metric
open scoped Topology ContDiff

namespace RadialPower.SharpSchauder

open RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)

private def diskRotationFun (u v : ℝ) (y : E) : E :=
  WithLp.toLp 2 ![v * y 0 - u * y 1, -u * y 0 - v * y 1]

private def diskRotation (u v : ℝ) (huv : u ^ 2 + v ^ 2 = 1) :
    E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := {
    toFun := diskRotationFun u v
    invFun := diskRotationFun u v
    left_inv := by
      intro y
      ext i
      fin_cases i
      · change
          v * (v * y 0 - u * y 1) -
            u * (-u * y 0 - v * y 1) = y 0
        linear_combination (y 0) * huv
      · change
          -u * (v * y 0 - u * y 1) -
            v * (-u * y 0 - v * y 1) = y 1
        linear_combination (y 1) * huv
    right_inv := by
      intro y
      ext i
      fin_cases i
      · change
          v * (v * y 0 - u * y 1) -
            u * (-u * y 0 - v * y 1) = y 0
        linear_combination (y 0) * huv
      · change
          -u * (v * y 0 - u * y 1) -
            v * (-u * y 0 - v * y 1) = y 1
        linear_combination (y 1) * huv
    map_add' := by
      intro y z
      ext i
      fin_cases i <;> simp [diskRotationFun] <;> ring
    map_smul' := by
      intro c y
      ext i
      fin_cases i <;> simp [diskRotationFun] <;> ring }
  norm_map' y := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    change
      (v * y 0 - u * y 1) ^ 2 +
        (-u * y 0 - v * y 1) ^ 2 = (y 0) ^ 2 + (y 1) ^ 2
    linear_combination ((y 0) ^ 2 + (y 1) ^ 2) * huv

private lemma disk_radicand_pos
    (R s : ℝ) (hR : 0 < R) (hs : |s| < R / 2) :
    0 < R ^ 2 - s ^ 2 := by
  have hsR : |s| < R := lt_trans hs (by linarith)
  have hsSq : s ^ 2 < R ^ 2 := by
    have h := (sq_lt_sq₀ (abs_nonneg s) (le_of_lt hR)).2 hsR
    simpa only [sq_abs] using h
  linarith

private lemma disk_scalar_graph
    (R s t : ℝ) (hR : 0 < R)
    (hs : |s| < R / 2) (ht : |t| < R / 2) :
    s ^ 2 + (t - R) ^ 2 < R ^ 2 ↔
      R - Real.sqrt (R ^ 2 - s ^ 2) < t := by
  have hrad := disk_radicand_pos R s hR hs
  have hq : 0 ≤ Real.sqrt (R ^ 2 - s ^ 2) := Real.sqrt_nonneg _
  have hqSq :
      (Real.sqrt (R ^ 2 - s ^ 2)) ^ 2 = R ^ 2 - s ^ 2 :=
    Real.sq_sqrt (le_of_lt hrad)
  have htR : 0 ≤ R - t := by
    have htUpper := (abs_lt.mp ht).2
    linarith
  calc
    s ^ 2 + (t - R) ^ 2 < R ^ 2 ↔
        (R - t) ^ 2 < (Real.sqrt (R ^ 2 - s ^ 2)) ^ 2 := by
      constructor <;> intro h <;> nlinarith
    _ ↔ R - t < Real.sqrt (R ^ 2 - s ^ 2) :=
      sq_lt_sq₀ htR hq
    _ ↔ R - Real.sqrt (R ^ 2 - s ^ 2) < t := by
      constructor <;> intro h <;> linarith

theorem actual_disk_C4_graph (R : ℝ) (hR : 0 < R) :
    ∀ x ∈ frontier (Metric.ball (0 : E) R),
      C4GraphBoundaryAt (Metric.ball (0 : E) R) x := by
  intro x hx
  rw [frontier_ball (0 : E) hR.ne'] at hx
  have hxNorm : ‖x‖ = R := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hx
  have hxSq : (x 0) ^ 2 + (x 1) ^ 2 = R ^ 2 := by
    have h := EuclideanSpace.real_norm_sq_eq x
    rw [hxNorm] at h
    simpa only [Fin.sum_univ_two] using h.symm
  let u : ℝ := x 0 / R
  let v : ℝ := x 1 / R
  have hu : x 0 = R * u := by
    dsimp [u]
    field_simp
  have hv : x 1 = R * v := by
    dsimp [v]
    field_simp
  have huv : u ^ 2 + v ^ 2 = 1 := by
    dsimp [u, v]
    field_simp
    nlinarith [hxSq]
  let e : E ≃ₗᵢ[ℝ] E := diskRotation u v huv
  let ψ : ℝ → ℝ := fun s => R - Real.sqrt (R ^ 2 - s ^ 2)
  let I : Set ℝ := Set.Ioo (-R / 2) (R / 2)
  let W : Set E := {y | |y 0| < R / 2 ∧ |y 1| < R / 2}
  have hW : IsOpen W := by
    exact
      (isOpen_lt (by fun_prop : Continuous (fun y : E => |y 0|))
        continuous_const).inter
      (isOpen_lt (by fun_prop : Continuous (fun y : E => |y 1|))
        continuous_const)
  have hψ : ContDiffOn ℝ 4 ψ I := by
    intro s hs
    have hsAbs : |s| < R / 2 := by
      apply abs_lt.mpr
      change -R / 2 < s ∧ s < R / 2 at hs
      constructor <;> linarith [hs.1, hs.2]
    have hrad : 0 < R ^ 2 - s ^ 2 :=
      disk_radicand_pos R s hR hsAbs
    apply ContDiffAt.contDiffWithinAt
    dsimp [ψ]
    fun_prop (disch := positivity)
  have hzeroI : (0 : ℝ) ∈ I := by
    change -R / 2 < 0 ∧ 0 < R / 2
    constructor <;> linarith
  have hψzero : ψ 0 = 0 := by
    dsimp [ψ]
    simp [Real.sqrt_sq (le_of_lt hR)]
  have hlift :
      euclideanGraphLift ψ (coordinatesToPlane (0, 0)) = (0 : E) := by
    ext i
    fin_cases i
    · change (0 : ℝ) = 0
      rfl
    · change 0 + ψ 0 = 0
      rw [hψzero]
      exact zero_add 0
  have hzeroW : (0 : E) ∈ W := by
    change |(0 : ℝ)| < R / 2 ∧ |(0 : ℝ)| < R / 2
    simp only [abs_zero]
    constructor <;> linarith
  have hchartSq (y : E) :
      ‖Rigid.chart e x y‖ ^ 2 = (y 0) ^ 2 + (y 1 - R) ^ 2 := by
    rw [Rigid.chart_apply, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    change
      (v * y 0 - u * y 1 + x 0) ^ 2 +
        (-u * y 0 - v * y 1 + x 1) ^ 2 =
          (y 0) ^ 2 + (y 1 - R) ^ 2
    rw [hu, hv]
    linear_combination ((y 0) ^ 2 + (y 1 - R) ^ 2) * huv
  refine ⟨e, x, ψ, I, W, 0, hW, isOpen_Ioo, hψ, hzeroI, ?_, ?_, ?_⟩
  · rw [hlift]
    exact hzeroW
  · rw [hlift, Rigid.chart_apply, map_zero, zero_add]
  · intro y hy
    change |y 0| < R / 2 ∧ |y 1| < R / 2 at hy
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm :
        ‖Rigid.chart e x y‖ < R ↔
          ‖Rigid.chart e x y‖ ^ 2 < R ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (le_of_lt hR)).symm
    rw [hnorm, hchartSq]
    exact disk_scalar_graph R (y 0) (y 1) hR hy.1 hy.2

end RadialPower.SharpSchauder
