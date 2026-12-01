import ReversePohozaevExponentialIntegral
import NecessaryMassTightness

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators

namespace RadialPower.ReversePohozaev

open RadialPower.ReducedEquations RadialPower.ProjectedLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem actual_poisson_normal_flux
    {u f : Plane → ℝ} {ξ : Plane} {R : ℝ}
    (hR : 0 < R)
    (hu : ∀ x ∈ closedBall ξ R, ContDiffAt ℝ 2 u x)
    (heq : ∀ x ∈ closedBall ξ R, -Laplacian.laplacian u x = f x) :
    (∫ θ in -Real.pi..Real.pi,
      R * circleNormalDerivative u (physicalCircle ξ R θ) θ) =
        -(∫ x in closedBall ξ R, f x) := by
  have hdiv (x : Plane) (hx : x ∈ closedBall ξ R) :
      fderiv ℝ (coordinatePartial u 0) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (coordinatePartial u 1) x (EuclideanSpace.single 1 1) =
          -f x := by
    have hlap := ProjectionWeak.laplacian_eq_coordinate_sum (hu x hx)
    have hsum :
        Laplacian.laplacian u x =
          fderiv ℝ (coordinatePartial u 0) x (EuclideanSpace.single 0 1) +
            fderiv ℝ (coordinatePartial u 1) x
              (EuclideanSpace.single 1 1) := by
      change Laplacian.laplacian u x =
        fderiv ℝ (fun z => fderiv ℝ u z (EuclideanSpace.single 0 1)) x
            (EuclideanSpace.single 0 1) +
          fderiv ℝ (fun z => fderiv ℝ u z (EuclideanSpace.single 1 1)) x
            (EuclideanSpace.single 1 1)
      simpa only [Fin.sum_univ_two, Function.comp_def] using hlap
    rw [← hsum]
    linarith [heq x hx]
  calc
    (∫ θ in -Real.pi..Real.pi,
        R * circleNormalDerivative u (physicalCircle ξ R θ) θ) =
        ∫ θ in -Real.pi..Real.pi,
          R * (coordinatePartial u 0 (physicalCircle ξ R θ) * Real.cos θ +
            coordinatePartial u 1 (physicalCircle ξ R θ) * Real.sin θ) := by
      apply intervalIntegral.integral_congr
      intro θ _
      simp only [circleNormalDerivative]
    _ = ∫ x in closedBall ξ R,
        fderiv ℝ (coordinatePartial u 0) x (EuclideanSpace.single 0 1) +
          fderiv ℝ (coordinatePartial u 1) x
            (EuclideanSpace.single 1 1) := by
      exact (physical_disk_divergence hR
        (fun x hx => coordinatePartial_contDiffAt (hu x hx) 0)
        (fun x hx => coordinatePartial_contDiffAt (hu x hx) 1)).symm
    _ = ∫ x in closedBall ξ R, -f x := by
      apply setIntegral_congr_fun measurableSet_closedBall
      intro x hx
      exact hdiv x hx
    _ = -(∫ x in closedBall ξ R, f x) := by
      rw [integral_neg]

theorem actual_entire_normal_flux_limit
    {u f : Plane → ℝ}
    (hu : ContDiff ℝ 2 u)
    (heq : ∀ x, -Laplacian.laplacian u x = f x)
    (hf : Integrable f) :
    Tendsto
      (fun R : ℝ =>
        ∫ θ in -Real.pi..Real.pi,
          R * circleNormalDerivative u (physicalCircle (0 : Plane) R θ) θ)
      atTop (𝓝 (-(∫ x, f x))) := by
  have hcover :
      AECover volume atTop (fun R : ℝ => closedBall (0 : Plane) R) :=
    aecover_closedBall tendsto_id
  have hmass :
      Tendsto
        (fun R : ℝ => ∫ x in closedBall (0 : Plane) R, f x)
        atTop (𝓝 (∫ x, f x)) :=
    hcover.integral_tendsto_of_countably_generated hf
  apply hmass.neg.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (actual_poisson_normal_flux hR
    (fun x _ => hu.contDiffAt)
    (fun x _ => heq x)).symm

theorem actual_entire_exponential_normal_flux_limits
    {u v : Plane → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v)
    (hpu : ∀ x, -Laplacian.laplacian u x = Real.exp (v x))
    (hpv : ∀ x, -Laplacian.laplacian v x = Real.exp (u x))
    (hexpU : Integrable (fun x => Real.exp (u x)))
    (hexpV : Integrable (fun x => Real.exp (v x))) :
    Tendsto
      (fun R : ℝ =>
        ∫ θ in -Real.pi..Real.pi,
          R * circleNormalDerivative u (physicalCircle (0 : Plane) R θ) θ)
      atTop (𝓝 (-(∫ x, Real.exp (v x)))) ∧
    Tendsto
      (fun R : ℝ =>
        ∫ θ in -Real.pi..Real.pi,
          R * circleNormalDerivative v (physicalCircle (0 : Plane) R θ) θ)
      atTop (𝓝 (-(∫ x, Real.exp (u x)))) := by
  exact ⟨actual_entire_normal_flux_limit hu hpu hexpV,
    actual_entire_normal_flux_limit hv hpv hexpU⟩

end RadialPower.ReversePohozaev
