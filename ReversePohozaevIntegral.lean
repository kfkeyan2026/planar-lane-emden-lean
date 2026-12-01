import ReversePohozaevRadialStress
import ReducedStressCoordinates

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set MeasureTheory
open scoped ContDiff BigOperators

namespace RadialPower.ReversePohozaev

open RadialPower.ReducedEquations RadialPower.ProjectedLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def circleNormalDerivative (u : Plane → ℝ) (x : Plane) (θ : ℝ) : ℝ :=
  coordinatePartial u 0 x * Real.cos θ +
    coordinatePartial u 1 x * Real.sin θ

def circleTangentDerivative (u : Plane → ℝ) (x : Plane) (θ : ℝ) : ℝ :=
  -coordinatePartial u 0 x * Real.sin θ +
    coordinatePartial u 1 x * Real.cos θ

theorem radial_stress_circle_formula
    (p q : ℝ) (u v : Plane → ℝ) (ξ : Plane) (R θ : ℝ) :
    R * (radialNonlinearStress p q u v ξ 0 (physicalCircle ξ R θ) * Real.cos θ +
      radialNonlinearStress p q u v ξ 1 (physicalCircle ξ R θ) * Real.sin θ) =
      R^2 * (circleNormalDerivative u (physicalCircle ξ R θ) θ *
        circleNormalDerivative v (physicalCircle ξ R θ) θ -
        circleTangentDerivative u (physicalCircle ξ R θ) θ *
        circleTangentDerivative v (physicalCircle ξ R θ) θ +
        nonlinearEnergy p q u v (physicalCircle ξ R θ)) := by
  have hx0 :
      physicalCircle ξ R θ 0 - ξ 0 = R * Real.cos θ := by
    rw [physicalCircle_eq_circle]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      circleNormal_zero]
    ring
  have hx1 :
      physicalCircle ξ R θ 1 - ξ 1 = R * Real.sin θ := by
    rw [physicalCircle_eq_circle]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      circleNormal_one]
    ring
  calc
    R * (radialNonlinearStress p q u v ξ 0 (physicalCircle ξ R θ) * Real.cos θ +
        radialNonlinearStress p q u v ξ 1 (physicalCircle ξ R θ) * Real.sin θ) =
        R^2 * (circleNormalDerivative u (physicalCircle ξ R θ) θ *
          circleNormalDerivative v (physicalCircle ξ R θ) θ -
          circleTangentDerivative u (physicalCircle ξ R θ) θ *
          circleTangentDerivative v (physicalCircle ξ R θ) θ +
          nonlinearEnergy p q u v (physicalCircle ξ R θ) *
            (Real.cos θ ^ 2 + Real.sin θ ^ 2)) := by
      simp only [radialNonlinearStress, Fin.sum_univ_two, hx0, hx1]
      simp [nonlinearStress, coordinateCrossStress, Fin.sum_univ_two,
        circleNormalDerivative, circleTangentDerivative]
      linear_combination
        (R^2 * nonlinearEnergy p q u v (physicalCircle ξ R θ)) *
          (Real.sin_sq_add_cos_sq θ)
    _ = _ := by
      rw [show Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 by
        simpa only [add_comm] using Real.sin_sq_add_cos_sq θ]
      rw [mul_one]

theorem actual_local_scalar_pohozaev {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {u v : Plane → ℝ} {ξ : Plane} {R : ℝ} (hR : 0 < R)
    (hu : ∀ x ∈ Metric.closedBall ξ R, ContDiffAt ℝ 2 u x)
    (hv : ∀ x ∈ Metric.closedBall ξ R, ContDiffAt ℝ 2 v x)
    (hpu : ∀ x ∈ Metric.closedBall ξ R,
      -Laplacian.laplacian u x = (max (v x) 0)^p)
    (hpv : ∀ x ∈ Metric.closedBall ξ R,
      -Laplacian.laplacian v x = (max (u x) 0)^q) :
    (∫ θ in -Real.pi..Real.pi, R^2 *
      (circleNormalDerivative u (physicalCircle ξ R θ) θ *
        circleNormalDerivative v (physicalCircle ξ R θ) θ -
        circleTangentDerivative u (physicalCircle ξ R θ) θ *
        circleTangentDerivative v (physicalCircle ξ R θ) θ +
        nonlinearEnergy p q u v (physicalCircle ξ R θ))) =
      2 * ∫ x in Metric.closedBall ξ R, nonlinearEnergy p q u v x := by
  have hdiv (x : Plane) (hx : x ∈ Metric.closedBall ξ R) :
      fderiv ℝ (radialNonlinearStress p q u v ξ 0) x
          (EuclideanSpace.single 0 1) +
        fderiv ℝ (radialNonlinearStress p q u v ξ 1) x
          (EuclideanSpace.single 1 1) =
        2 * nonlinearEnergy p q u v x := by
    simpa only [Fin.sum_univ_two, coordinatePartial] using
      (radialNonlinearStress_divergence hp hq
        (ξ := ξ) (hu x hx) (hv x hx) (hpu x hx) (hpv x hx))
  calc
    (∫ θ in -Real.pi..Real.pi, R^2 *
        (circleNormalDerivative u (physicalCircle ξ R θ) θ *
          circleNormalDerivative v (physicalCircle ξ R θ) θ -
          circleTangentDerivative u (physicalCircle ξ R θ) θ *
          circleTangentDerivative v (physicalCircle ξ R θ) θ +
          nonlinearEnergy p q u v (physicalCircle ξ R θ))) =
        ∫ θ in -Real.pi..Real.pi, R *
          (radialNonlinearStress p q u v ξ 0 (physicalCircle ξ R θ) *
              Real.cos θ +
            radialNonlinearStress p q u v ξ 1 (physicalCircle ξ R θ) *
              Real.sin θ) := by
      apply intervalIntegral.integral_congr
      intro θ _
      exact (radial_stress_circle_formula p q u v ξ R θ).symm
    _ = ∫ x in Metric.closedBall ξ R,
        fderiv ℝ (radialNonlinearStress p q u v ξ 0) x
            (EuclideanSpace.single 0 1) +
          fderiv ℝ (radialNonlinearStress p q u v ξ 1) x
            (EuclideanSpace.single 1 1) := by
      exact (physical_disk_divergence hR
        (fun x hx =>
          radialNonlinearStress_contDiffAt hp hq (hu x hx) (hv x hx) 0)
        (fun x hx =>
          radialNonlinearStress_contDiffAt hp hq (hu x hx) (hv x hx) 1)).symm
    _ = ∫ x in Metric.closedBall ξ R,
        2 * nonlinearEnergy p q u v x := by
      apply setIntegral_congr_fun measurableSet_closedBall
      intro x hx
      exact hdiv x hx
    _ = 2 * ∫ x in Metric.closedBall ξ R,
        nonlinearEnergy p q u v x := by
      rw [integral_const_mul]

end RadialPower.ReversePohozaev
