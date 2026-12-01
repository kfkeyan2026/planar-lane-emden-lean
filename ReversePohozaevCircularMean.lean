import ReversePohozaevNormalFlux
import ReducedC1CompactIntegral

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

namespace RadialPower.ReversePohozaev

open RadialPower.ReducedEquations RadialPower.ProjectedLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def circularMean (u : Plane → ℝ) (R : ℝ) : ℝ :=
  (∫ θ in -Real.pi..Real.pi, u (physicalCircle (0 : Plane) R θ)) /
    (2 * Real.pi)

private theorem circularMean_normal_expansion (θ : ℝ) :
    circleNormal θ =
      Real.cos θ • (EuclideanSpace.single 0 1 : Plane) +
        Real.sin θ • (EuclideanSpace.single 1 1 : Plane) := by
  ext i
  fin_cases i <;>
    simp [circleNormal_zero, circleNormal_one, EuclideanSpace.single,
      PiLp.add_apply, PiLp.smul_apply]

private theorem circularMean_circle_contDiff :
    ContDiff ℝ 1
      (fun z : ℝ × ℝ => physicalCircle (0 : Plane) z.1 z.2) := by
  have hn : ContDiff ℝ 1 (fun z : ℝ × ℝ => circleNormal z.2) := by
    have h :
        ContDiff ℝ 1 (fun z : ℝ × ℝ =>
          Real.cos z.2 • (EuclideanSpace.single 0 1 : Plane) +
            Real.sin z.2 • (EuclideanSpace.single 1 1 : Plane)) :=
      ((Real.contDiff_cos.comp contDiff_snd).smul contDiff_const).add
        ((Real.contDiff_sin.comp contDiff_snd).smul contDiff_const)
    simpa only [← circularMean_normal_expansion] using h
  simp only [physicalCircle_eq_circle, zero_add]
  convert contDiff_fst.smul hn using 1
  funext z
  rfl

private theorem circularMean_fderiv_normal
    (u : Plane → ℝ) (x : Plane) (θ : ℝ) :
    fderiv ℝ u x (circleNormal θ) = circleNormalDerivative u x θ := by
  rw [circularMean_normal_expansion]
  simp only [map_add, map_smul, smul_eq_mul, circleNormalDerivative,
    coordinatePartial]
  ring

theorem circularMean_hasDerivAt
    {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) (R : ℝ) :
    HasDerivAt (circularMean u)
      ((∫ θ in -Real.pi..Real.pi,
        circleNormalDerivative u (physicalCircle (0 : Plane) R θ) θ) /
          (2 * Real.pi)) R := by
  have hC1 :
      ContDiff ℝ 1 (fun z : ℝ × ℝ =>
        u (physicalCircle (0 : Plane) z.1 z.2)) :=
    (hu.of_le (by norm_num)).comp circularMean_circle_contDiff
  have hp (i : Fin 2) : Continuous (coordinatePartial u i) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (coordinatePartial_contDiffAt hu.contDiffAt i).continuousAt
  have hF' :
      Continuous (fun z : ℝ × ℝ =>
        circleNormalDerivative u (physicalCircle (0 : Plane) z.1 z.2) z.2) := by
    exact
      ((hp 0).comp circularMean_circle_contDiff.continuous).mul
          (Real.continuous_cos.comp continuous_snd) |>.add
        (((hp 1).comp circularMean_circle_contDiff.continuous).mul
          (Real.continuous_sin.comp continuous_snd))
  have hd (t θ : ℝ) :
      HasDerivAt
        (fun s : ℝ => u (physicalCircle (0 : Plane) s θ))
        (circleNormalDerivative u (physicalCircle (0 : Plane) t θ) θ) t := by
    have hc :
        HasDerivAt (fun s : ℝ => physicalCircle (0 : Plane) s θ)
          (circleNormal θ) t := by
      simpa only [physicalCircle_eq_circle, zero_add, one_smul, id_eq] using
        (hasDerivAt_id t).smul_const (circleNormal θ)
    have h :=
      ((hu.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt
        t hc
    simpa only [Function.comp_def, circularMean_fderiv_normal] using h
  have hint :
      HasDerivAt
        (fun t : ℝ =>
          ∫ θ in -Real.pi..Real.pi, u (physicalCircle (0 : Plane) t θ))
        (∫ θ in -Real.pi..Real.pi,
          circleNormalDerivative u (physicalCircle (0 : Plane) R θ) θ) R :=
    RadialPower.ReducedC1.compact_interval_parameter_hasDerivAt
      (U := Set.univ) isOpen_univ (Set.mem_univ R)
      (by linarith [Real.pi_pos])
      (fun t θ => u (physicalCircle (0 : Plane) t θ))
      (fun t θ =>
        circleNormalDerivative u (physicalCircle (0 : Plane) t θ) θ)
      hC1.continuous.continuousOn hF'.continuousOn
      (fun t _ θ _ => hd t θ)
  change HasDerivAt
    (fun t : ℝ =>
      (∫ θ in -Real.pi..Real.pi, u (physicalCircle (0 : Plane) t θ)) /
        (2 * Real.pi)) _ R
  exact hint.div_const (2 * Real.pi)

theorem circularMean_poisson_derivative
    {u f : Plane → ℝ}
    (hu : ContDiff ℝ 2 u)
    (heq : ∀ x, -Laplacian.laplacian u x = f x)
    {R : ℝ} (hR : 0 < R) :
    HasDerivAt (circularMean u)
      (-(∫ x in closedBall (0 : Plane) R, f x) /
        (2 * Real.pi * R)) R := by
  have hflux :
      R * (∫ θ in -Real.pi..Real.pi,
        circleNormalDerivative u (physicalCircle (0 : Plane) R θ) θ) =
          -(∫ x in closedBall (0 : Plane) R, f x) := by
    simpa only [intervalIntegral.integral_const_mul] using
      actual_poisson_normal_flux hR
        (fun x _ => hu.contDiffAt) (fun x _ => heq x)
  have hvalue :
      (∫ θ in -Real.pi..Real.pi,
        circleNormalDerivative u (physicalCircle (0 : Plane) R θ) θ) /
          (2 * Real.pi) =
      -(∫ x in closedBall (0 : Plane) R, f x) /
        (2 * Real.pi * R) := by
    rw [← hflux]
    field_simp [ne_of_gt hR, ne_of_gt Real.pi_pos]
  rw [← hvalue]
  exact circularMean_hasDerivAt hu R

theorem circularMean_logSlope_limit
    {u f : Plane → ℝ}
    (hu : ContDiff ℝ 2 u)
    (heq : ∀ x, -Laplacian.laplacian u x = f x)
    (hf : Integrable f) :
    Tendsto (fun R : ℝ => R * deriv (circularMean u) R)
      atTop (𝓝 (-(∫ x, f x) / (2 * Real.pi))) := by
  have hcover :
      AECover volume atTop (fun R : ℝ => closedBall (0 : Plane) R) :=
    aecover_closedBall tendsto_id
  have hmass :
      Tendsto
        (fun R : ℝ => ∫ x in closedBall (0 : Plane) R, f x)
        atTop (𝓝 (∫ x, f x)) :=
    hcover.integral_tendsto_of_countably_generated hf
  apply (hmass.neg.div_const (2 * Real.pi)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [(circularMean_poisson_derivative hu heq hR).deriv]
  field_simp [ne_of_gt hR, ne_of_gt Real.pi_pos]

end RadialPower.ReversePohozaev
