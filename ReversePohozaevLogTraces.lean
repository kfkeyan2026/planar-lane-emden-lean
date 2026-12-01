import ReversePohozaevIntegral
import ReducedLogPoleGradient

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set
open scoped ContDiff

namespace RadialPower.ReversePohozaev

open RadialPower.ReducedEquations RadialPower.ProjectedLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem coordinate_abs_le_norm (z : Plane) (i : Fin 2) :
    |z i| ≤ ‖z‖ := by
  calc
    |z i| = |inner ℝ z (EuclideanSpace.single i 1)| := by
      simp [EuclideanSpace.inner_single_right]
    _ ≤ ‖z‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
      abs_real_inner_le_norm z (EuclideanSpace.single i 1)
    _ = ‖z‖ := by simp

private theorem two_coordinate_projection_bound
    {p q s t ε : ℝ} (hε : 0 ≤ ε)
    (hp : |p| ≤ ε) (hq : |q| ≤ ε)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    |p * s + q * t| ≤ 2 * ε := by
  have hps : |p| * |s| ≤ ε :=
    by simpa using mul_le_mul hp hs (abs_nonneg s) hε
  have hqt : |q| * |t| ≤ ε :=
    by simpa using mul_le_mul hq ht (abs_nonneg t) hε
  calc
    |p * s + q * t| ≤ |p * s| + |q * t| := abs_add_le _ _
    _ = |p| * |s| + |q| * |t| := by rw [abs_mul, abs_mul]
    _ ≤ 2 * ε := by linarith

theorem logarithmic_pole_circle_traces {R a θ : ℝ} (hR : 0 < R)
    {H : Plane → ℝ}
    (hH : DifferentiableAt ℝ H (physicalCircle 0 R θ)) :
    circleNormalDerivative (logPolePotential 0 (2 * Real.pi * a) H)
        (physicalCircle 0 R θ) θ =
      -a / R + circleNormalDerivative H (physicalCircle 0 R θ) θ ∧
    circleTangentDerivative (logPolePotential 0 (2 * Real.pi * a) H)
        (physicalCircle 0 R θ) θ =
      circleTangentDerivative H (physicalCircle 0 R θ) θ := by
  have hh : DifferentiableAt ℝ H (0 + R • circleNormal θ) := by
    simpa only [physicalCircle_eq_circle] using hH
  have hg := smoothGrad_logPolePotential_circle
    (ξ := (0 : Plane)) (c := 2 * Real.pi * a) hR hh
  have hc : -(2 * Real.pi * a) / (2 * Real.pi * R) = -a / R := by
    field_simp [Real.pi_ne_zero, ne_of_gt hR]
  rw [hc] at hg
  have hg' :
      DeGiorgi.smoothGradField (logPolePotential 0 (2 * Real.pi * a) H)
          (physicalCircle 0 R θ) =
        (-a / R) • circleNormal θ +
          DeGiorgi.smoothGradField H (physicalCircle 0 R θ) := by
    simpa only [physicalCircle_eq_circle] using hg
  have h0 :
      coordinatePartial (logPolePotential 0 (2 * Real.pi * a) H) 0
          (physicalCircle 0 R θ) =
        (-a / R) * Real.cos θ +
          coordinatePartial H 0 (physicalCircle 0 R θ) := by
    simpa [smoothGradField_coordinate, circleNormal,
      ProjectionBoundaryGeometry.coordinatesToPlane, smul_eq_mul] using
      congrArg (fun z : Plane => z 0) hg'
  have h1 :
      coordinatePartial (logPolePotential 0 (2 * Real.pi * a) H) 1
          (physicalCircle 0 R θ) =
        (-a / R) * Real.sin θ +
          coordinatePartial H 1 (physicalCircle 0 R θ) := by
    simpa [smoothGradField_coordinate, circleNormal,
      ProjectionBoundaryGeometry.coordinatesToPlane, smul_eq_mul] using
      congrArg (fun z : Plane => z 1) hg'
  constructor
  · unfold circleNormalDerivative
    rw [h0, h1]
    calc
      _ = (-a / R) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) +
          (coordinatePartial H 0 (physicalCircle 0 R θ) * Real.cos θ +
            coordinatePartial H 1 (physicalCircle 0 R θ) * Real.sin θ) := by
        ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring
  · unfold circleTangentDerivative
    rw [h0, h1]
    ring

theorem circle_trace_difference_bound {U V : Plane → ℝ}
    {x : Plane} {θ ε : ℝ}
    (hε : 0 ≤ ε)
    (hgrad :
      ‖DeGiorgi.smoothGradField U x - DeGiorgi.smoothGradField V x‖ ≤ ε) :
    |circleNormalDerivative U x θ - circleNormalDerivative V x θ| ≤ 2 * ε ∧
    |circleTangentDerivative U x θ - circleTangentDerivative V x θ| ≤ 2 * ε := by
  have hc (i : Fin 2) :
      |coordinatePartial U i x - coordinatePartial V i x| ≤ ε := by
    have hi := (coordinate_abs_le_norm
      (DeGiorgi.smoothGradField U x - DeGiorgi.smoothGradField V x) i).trans hgrad
    simpa [smoothGradField_coordinate] using hi
  constructor
  · have hb := two_coordinate_projection_bound hε (hc 0) (hc 1)
      (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)
    have he :
        circleNormalDerivative U x θ - circleNormalDerivative V x θ =
          (coordinatePartial U 0 x - coordinatePartial V 0 x) * Real.cos θ +
            (coordinatePartial U 1 x - coordinatePartial V 1 x) * Real.sin θ := by
      unfold circleNormalDerivative
      ring
    rw [he]
    exact hb
  · have hn :
        |-(coordinatePartial U 0 x - coordinatePartial V 0 x)| ≤ ε := by
      simpa only [abs_neg] using hc 0
    have hb := two_coordinate_projection_bound hε hn (hc 1)
      (Real.abs_sin_le_one θ) (Real.abs_cos_le_one θ)
    have he :
        circleTangentDerivative U x θ - circleTangentDerivative V x θ =
          (-(coordinatePartial U 0 x - coordinatePartial V 0 x)) * Real.sin θ +
            (coordinatePartial U 1 x - coordinatePartial V 1 x) * Real.cos θ := by
      unfold circleTangentDerivative
      ring
    rw [he]
    exact hb

end RadialPower.ReversePohozaev
