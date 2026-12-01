import ReversePohozaevNormalized

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace RadialPower.ReversePohozaev

open RadialPower.ReducedEquations RadialPower.ProjectedLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem normalized_boundary_flux_le_sources {p q A B e : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hA : 0 < A) (hB : 0 < B) (he : 0 ≤ e)
    {u v : Plane → ℝ} {ξ : Plane} {R : ℝ} (hR : 0 < R)
    (hu : ∀ x ∈ Metric.closedBall ξ R, ContDiffAt ℝ 2 u x)
    (hv : ∀ x ∈ Metric.closedBall ξ R, ContDiffAt ℝ 2 v x)
    (hupos : ∀ x ∈ Metric.closedBall ξ R, 0 < u x)
    (hvpos : ∀ x ∈ Metric.closedBall ξ R, 0 < v x)
    (huBound : ∀ x ∈ Metric.closedBall ξ R, u x / A ≤ 1 + e)
    (hvBound : ∀ x ∈ Metric.closedBall ξ R, v x / B ≤ 1 + e)
    (hpu : ∀ x ∈ Metric.closedBall ξ R, -Laplacian.laplacian u x = (v x)^p)
    (hpv : ∀ x ∈ Metric.closedBall ξ R, -Laplacian.laplacian v x = (u x)^q) :
    (∫ θ in -Real.pi..Real.pi, R^2 *
      (circleNormalDerivative (fun x => q / A * u x) (physicalCircle ξ R θ) θ *
        circleNormalDerivative (fun x => p / B * v x) (physicalCircle ξ R θ) θ -
        circleTangentDerivative (fun x => q / A * u x) (physicalCircle ξ R θ) θ *
        circleTangentDerivative (fun x => p / B * v x) (physicalCircle ξ R θ) θ)) ≤
      2 * (1 + e) * ((q / A) * (∫ x in Metric.closedBall ξ R, (v x)^p) +
        (p / B) * (∫ x in Metric.closedBall ξ R, (u x)^q)) := by
  have hcircle (θ : ℝ) :
      physicalCircle ξ R θ ∈ Metric.closedBall ξ R := by
    rw [physicalCircle_eq_circle]
    exact circlePoint_mem_closedBall ξ hR.le θ
  have hc : Continuous (physicalCircle ξ R) := by
    have hc' : Continuous (fun θ : ℝ => ξ + R • circleNormal θ) :=
      continuous_const.add (circleNormal_continuous.const_smul R)
    have hEq : physicalCircle ξ R = (fun θ : ℝ => ξ + R • circleNormal θ) := by
      funext θ
      simp only [physicalCircle_eq_circle]
    rw [hEq]
    exact hc'
  have huC : ContinuousOn u (Metric.closedBall ξ R) :=
    fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hvC : ContinuousOn v (Metric.closedBall ξ R) :=
    fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have huqC : ContinuousOn (fun x => (u x)^q) (Metric.closedBall ξ R) :=
    huC.rpow_const (fun _ _ => Or.inr hq.le)
  have hvpC : ContinuousOn (fun x => (v x)^p) (Metric.closedBall ξ R) :=
    hvC.rpow_const (fun _ _ => Or.inr hp.le)
  have hPC : ContinuousOn
      (fun x => normalizedPrimitive p q A B (u x) (v x))
      (Metric.closedBall ξ R) := by
    unfold normalizedPrimitive
    exact ((continuousOn_const.mul (hvC.div_const B)).mul
      (continuousOn_const.mul hvpC)).add
      ((continuousOn_const.mul (huC.div_const A)).mul
        (continuousOn_const.mul huqC))
  have huI : IntegrableOn (fun x => (u x)^q) (Metric.closedBall ξ R) :=
    huqC.integrableOn_compact (isCompact_closedBall ξ R)
  have hvI : IntegrableOn (fun x => (v x)^p) (Metric.closedBall ξ R) :=
    hvpC.integrableOn_compact (isCompact_closedBall ξ R)
  have hPI : IntegrableOn
      (fun x => normalizedPrimitive p q A B (u x) (v x))
      (Metric.closedBall ξ R) :=
    hPC.integrableOn_compact (isCompact_closedBall ξ R)
  have hSI : IntegrableOn
      (fun x => (1 + e) * (q / A * (v x)^p + p / B * (u x)^q))
      (Metric.closedBall ξ R) :=
    ((hvI.const_mul (q / A)).add (huI.const_mul (p / B))).const_mul (1 + e)
  have hbound (x : Plane) (hx : x ∈ Metric.closedBall ξ R) :
      0 ≤ normalizedPrimitive p q A B (u x) (v x) ∧
        normalizedPrimitive p q A B (u x) (v x) ≤
          (1 + e) * (q / A * (v x)^p + p / B * (u x)^q) :=
    normalized_primitive_nonneg_bound hp hq hA hB
      (hupos x hx).le (hvpos x hx).le he (huBound x hx) (hvBound x hx)
  have hdisk :
      (∫ x in Metric.closedBall ξ R, normalizedPrimitive p q A B (u x) (v x)) ≤
        (1 + e) * ((q / A) * (∫ x in Metric.closedBall ξ R, (v x)^p) +
          (p / B) * (∫ x in Metric.closedBall ξ R, (u x)^q)) := by
    calc
      _ ≤ ∫ x in Metric.closedBall ξ R,
          (1 + e) * (q / A * (v x)^p + p / B * (u x)^q) :=
        setIntegral_mono_on hPI hSI measurableSet_closedBall
          (fun x hx => (hbound x hx).2)
      _ = _ := by
        rw [integral_const_mul, integral_add
          (hvI.const_mul (q / A)) (huI.const_mul (p / B)),
          integral_const_mul, integral_const_mul]
  have huCircle : Continuous (fun θ => u (physicalCircle ξ R θ)) := by
    exact continuous_iff_continuousAt.mpr
      (fun θ => (hu _ (hcircle θ)).continuousAt.comp hc.continuousAt)
  have hvCircle : Continuous (fun θ => v (physicalCircle ξ R θ)) := by
    exact continuous_iff_continuousAt.mpr
      (fun θ => (hv _ (hcircle θ)).continuousAt.comp hc.continuousAt)
  have hPCircle : Continuous (fun θ =>
      normalizedPrimitive p q A B
        (u (physicalCircle ξ R θ)) (v (physicalCircle ξ R θ))) := by
    unfold normalizedPrimitive
    exact ((continuous_const.mul (hvCircle.div_const B)).mul
      (continuous_const.mul (hvCircle.rpow_const (fun _ => Or.inr hp.le)))).add
      ((continuous_const.mul (huCircle.div_const A)).mul
        (continuous_const.mul (huCircle.rpow_const (fun _ => Or.inr hq.le))))
  have hpartial (f : Plane → ℝ)
      (hf : ∀ x ∈ Metric.closedBall ξ R, ContDiffAt ℝ 2 f x)
      (i : Fin 2) :
      Continuous (fun θ => coordinatePartial f i (physicalCircle ξ R θ)) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    unfold coordinatePartial
    exact (((hf _ (hcircle θ)).continuousAt_fderiv (by norm_num)).clm_apply
      continuousAt_const).comp hc.continuousAt
  have hnormal (f : Plane → ℝ)
      (hf : ∀ x ∈ Metric.closedBall ξ R, ContDiffAt ℝ 2 f x) :
      Continuous (fun θ => circleNormalDerivative f (physicalCircle ξ R θ) θ) := by
    have h0 := hpartial f hf 0
    have h1 := hpartial f hf 1
    unfold circleNormalDerivative
    fun_prop
  have htangent (f : Plane → ℝ)
      (hf : ∀ x ∈ Metric.closedBall ξ R, ContDiffAt ℝ 2 f x) :
      Continuous (fun θ => circleTangentDerivative f (physicalCircle ξ R θ) θ) := by
    have h0 := hpartial f hf 0
    have h1 := hpartial f hf 1
    unfold circleTangentDerivative
    fun_prop
  have huScaled : ∀ x ∈ Metric.closedBall ξ R,
      ContDiffAt ℝ 2 (fun y => q / A * u y) x :=
    fun x hx => contDiffAt_const.mul (hu x hx)
  have hvScaled : ∀ x ∈ Metric.closedBall ξ R,
      ContDiffAt ℝ 2 (fun y => p / B * v y) x :=
    fun x hx => contDiffAt_const.mul (hv x hx)
  have hfluxC : Continuous (fun θ => R^2 *
      (circleNormalDerivative (fun x => q / A * u x) (physicalCircle ξ R θ) θ *
        circleNormalDerivative (fun x => p / B * v x) (physicalCircle ξ R θ) θ -
        circleTangentDerivative (fun x => q / A * u x) (physicalCircle ξ R θ) θ *
        circleTangentDerivative (fun x => p / B * v x) (physicalCircle ξ R θ) θ)) :=
    continuous_const.mul
      (((hnormal _ huScaled).mul (hnormal _ hvScaled)).sub
        ((htangent _ huScaled).mul (htangent _ hvScaled)))
  have hfullC : Continuous (fun θ => R^2 *
      (circleNormalDerivative (fun x => q / A * u x) (physicalCircle ξ R θ) θ *
        circleNormalDerivative (fun x => p / B * v x) (physicalCircle ξ R θ) θ -
        circleTangentDerivative (fun x => q / A * u x) (physicalCircle ξ R θ) θ *
        circleTangentDerivative (fun x => p / B * v x) (physicalCircle ξ R θ) θ +
        normalizedPrimitive p q A B
          (u (physicalCircle ξ R θ)) (v (physicalCircle ξ R θ)))) :=
    continuous_const.mul
      ((((hnormal _ huScaled).mul (hnormal _ hvScaled)).sub
        ((htangent _ huScaled).mul (htangent _ hvScaled))).add hPCircle)
  calc
    _ ≤ ∫ θ in -Real.pi..Real.pi, R^2 *
        (circleNormalDerivative (fun x => q / A * u x) (physicalCircle ξ R θ) θ *
          circleNormalDerivative (fun x => p / B * v x) (physicalCircle ξ R θ) θ -
          circleTangentDerivative (fun x => q / A * u x) (physicalCircle ξ R θ) θ *
          circleTangentDerivative (fun x => p / B * v x) (physicalCircle ξ R θ) θ +
          normalizedPrimitive p q A B
            (u (physicalCircle ξ R θ)) (v (physicalCircle ξ R θ))) := by
      apply intervalIntegral.integral_mono_on
        (by linarith [Real.pi_pos])
        (hfluxC.intervalIntegrable (μ := volume) _ _)
        (hfullC.intervalIntegrable (μ := volume) _ _)
      intro θ _
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (hbound _ (hcircle θ)).1) (sq_nonneg R)
    _ = 2 * ∫ x in Metric.closedBall ξ R,
        normalizedPrimitive p q A B (u x) (v x) :=
      normalized_local_scalar_pohozaev hp hq hA hB hR hu hv hupos hvpos hpu hpv
    _ ≤ 2 * ((1 + e) *
        ((q / A) * (∫ x in Metric.closedBall ξ R, (v x)^p) +
          (p / B) * (∫ x in Metric.closedBall ξ R, (u x)^q))) :=
      mul_le_mul_of_nonneg_left hdisk (by norm_num)
    _ = _ := by ring

end RadialPower.ReversePohozaev
