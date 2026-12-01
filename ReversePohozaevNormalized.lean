import ReversePohozaevIntegral
import ReversePohozaevPrimitive
import ReducedVectorPohozaev

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace RadialPower.ReversePohozaev

open Set MeasureTheory
open scoped ContDiff
open RadialPower.ReducedEquations RadialPower.ProjectedLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem normalized_local_scalar_pohozaev {p q A B : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hA : 0 < A) (hB : 0 < B)
    {u v : Plane → ℝ} {ξ : Plane} {R : ℝ} (hR : 0 < R)
    (hu : ∀ x ∈ Metric.closedBall ξ R, ContDiffAt ℝ 2 u x)
    (hv : ∀ x ∈ Metric.closedBall ξ R, ContDiffAt ℝ 2 v x)
    (hupos : ∀ x ∈ Metric.closedBall ξ R, 0 < u x)
    (hvpos : ∀ x ∈ Metric.closedBall ξ R, 0 < v x)
    (hpu : ∀ x ∈ Metric.closedBall ξ R,
      -Laplacian.laplacian u x = (v x)^p)
    (hpv : ∀ x ∈ Metric.closedBall ξ R,
      -Laplacian.laplacian v x = (u x)^q) :
    (∫ θ in -Real.pi..Real.pi, R^2 *
      (circleNormalDerivative (fun x => q / A * u x) (physicalCircle ξ R θ) θ *
        circleNormalDerivative (fun x => p / B * v x) (physicalCircle ξ R θ) θ -
        circleTangentDerivative (fun x => q / A * u x) (physicalCircle ξ R θ) θ *
        circleTangentDerivative (fun x => p / B * v x) (physicalCircle ξ R θ) θ +
        normalizedPrimitive p q A B
          (u (physicalCircle ξ R θ)) (v (physicalCircle ξ R θ)))) =
      2 * ∫ x in Metric.closedBall ξ R,
        normalizedPrimitive p q A B (u x) (v x) := by
  let c : ℝ := p * q / (A * B)
  have hpartial (f : Plane → ℝ) (a : ℝ) (x : Plane)
      (hf : DifferentiableAt ℝ f x) (i : Fin 2) :
      coordinatePartial (fun y => a * f y) i x =
        a * coordinatePartial f i x := by
    have hd := (hf.hasFDerivAt.const_mul a).fderiv
    simpa only [coordinatePartial, smul_apply, smul_eq_mul]
      using congrArg
        (fun L : Plane →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hd
  have hnormal (f : Plane → ℝ) (a : ℝ) (x : Plane) (θ : ℝ)
      (hf : DifferentiableAt ℝ f x) :
      circleNormalDerivative (fun y => a * f y) x θ =
        a * circleNormalDerivative f x θ := by
    unfold circleNormalDerivative
    rw [hpartial f a x hf 0, hpartial f a x hf 1]
    ring
  have htangent (f : Plane → ℝ) (a : ℝ) (x : Plane) (θ : ℝ)
      (hf : DifferentiableAt ℝ f x) :
      circleTangentDerivative (fun y => a * f y) x θ =
        a * circleTangentDerivative f x θ := by
    unfold circleTangentDerivative
    rw [hpartial f a x hf 0, hpartial f a x hf 1]
    ring
  have hcircle (θ : ℝ) :
      physicalCircle ξ R θ ∈ Metric.closedBall ξ R := by
    rw [physicalCircle_eq_circle]
    exact circlePoint_mem_closedBall ξ hR.le θ
  have henergy (x : Plane) (hx : x ∈ Metric.closedBall ξ R) :
      normalizedPrimitive p q A B (u x) (v x) =
        c * nonlinearEnergy p q u v x := by
    rw [normalized_primitive_identity hp hq hA hB
      (hupos x hx) (hvpos x hx)]
    simp only [nonlinearEnergy, max_eq_left (hupos x hx).le,
      max_eq_left (hvpos x hx).le, c]
  have hcoefficient : (q / A) * (p / B) = c := by
    dsimp [c]
    field_simp
  have hboundary (θ : ℝ) :
      R^2 *
        (circleNormalDerivative (fun x => q / A * u x)
            (physicalCircle ξ R θ) θ *
          circleNormalDerivative (fun x => p / B * v x)
            (physicalCircle ξ R θ) θ -
          circleTangentDerivative (fun x => q / A * u x)
            (physicalCircle ξ R θ) θ *
          circleTangentDerivative (fun x => p / B * v x)
            (physicalCircle ξ R θ) θ +
          normalizedPrimitive p q A B
            (u (physicalCircle ξ R θ)) (v (physicalCircle ξ R θ))) =
        c * (R^2 *
          (circleNormalDerivative u (physicalCircle ξ R θ) θ *
            circleNormalDerivative v (physicalCircle ξ R θ) θ -
            circleTangentDerivative u (physicalCircle ξ R θ) θ *
            circleTangentDerivative v (physicalCircle ξ R θ) θ +
            nonlinearEnergy p q u v (physicalCircle ξ R θ))) := by
    have hdu : DifferentiableAt ℝ u (physicalCircle ξ R θ) :=
      (hu _ (hcircle θ)).differentiableAt (by norm_num)
    have hdv : DifferentiableAt ℝ v (physicalCircle ξ R θ) :=
      (hv _ (hcircle θ)).differentiableAt (by norm_num)
    rw [hnormal u (q / A) _ θ hdu, hnormal v (p / B) _ θ hdv,
      htangent u (q / A) _ θ hdu, htangent v (p / B) _ θ hdv,
      henergy _ (hcircle θ)]
    calc
      _ = R^2 *
          (((q / A) * (p / B)) *
              (circleNormalDerivative u (physicalCircle ξ R θ) θ *
                circleNormalDerivative v (physicalCircle ξ R θ) θ -
                circleTangentDerivative u (physicalCircle ξ R θ) θ *
                circleTangentDerivative v (physicalCircle ξ R θ) θ) +
            c * nonlinearEnergy p q u v (physicalCircle ξ R θ)) := by ring
      _ = _ := by rw [hcoefficient]; ring
  have hactual :=
    actual_local_scalar_pohozaev hp hq hR hu hv
      (fun x hx => by
        simpa only [max_eq_left (hvpos x hx).le] using hpu x hx)
      (fun x hx => by
        simpa only [max_eq_left (hupos x hx).le] using hpv x hx)
  have hdisk :
      (∫ x in Metric.closedBall ξ R,
        normalizedPrimitive p q A B (u x) (v x)) =
      c * ∫ x in Metric.closedBall ξ R, nonlinearEnergy p q u v x := by
    calc
      _ = ∫ x in Metric.closedBall ξ R, c * nonlinearEnergy p q u v x := by
        apply setIntegral_congr_fun measurableSet_closedBall
        intro x hx
        exact henergy x hx
      _ = _ := by rw [integral_const_mul]
  calc
    _ = ∫ θ in -Real.pi..Real.pi, c * (R^2 *
        (circleNormalDerivative u (physicalCircle ξ R θ) θ *
          circleNormalDerivative v (physicalCircle ξ R θ) θ -
          circleTangentDerivative u (physicalCircle ξ R θ) θ *
          circleTangentDerivative v (physicalCircle ξ R θ) θ +
          nonlinearEnergy p q u v (physicalCircle ξ R θ))) := by
      apply intervalIntegral.integral_congr
      intro θ _
      exact hboundary θ
    _ = c * (∫ θ in -Real.pi..Real.pi, R^2 *
        (circleNormalDerivative u (physicalCircle ξ R θ) θ *
          circleNormalDerivative v (physicalCircle ξ R θ) θ -
          circleTangentDerivative u (physicalCircle ξ R θ) θ *
          circleTangentDerivative v (physicalCircle ξ R θ) θ +
          nonlinearEnergy p q u v (physicalCircle ξ R θ))) := by
      rw [intervalIntegral.integral_const_mul]
    _ = 2 * (c * ∫ x in Metric.closedBall ξ R,
        nonlinearEnergy p q u v x) := by
      rw [hactual]
      ring
    _ = _ := by rw [hdisk]

end RadialPower.ReversePohozaev
