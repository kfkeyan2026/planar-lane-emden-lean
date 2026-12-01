import ReversePohozaevSingularFlux
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

namespace PlanarPDE.AllPathSourceRobin

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
open RadialPower.ReversePohozaev
open RadialPower.ReducedEquations
open RadialPower.ProjectedLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem translated_contDiffOn
    {ξ : Plane} {R : ℝ} {H : Plane → ℝ}
    (hH : ContDiffOn ℝ 1 H (ball ξ (2 * R))) :
    ContDiffOn ℝ 1 (fun z : Plane => H (ξ + z))
      (ball 0 (2 * R)) := by
  have ht : ContDiffOn ℝ 1 (fun z : Plane => ξ + z)
      (ball 0 (2 * R)) :=
    (contDiff_const.add contDiff_id).contDiffOn
  apply hH.comp ht
  intro z hz
  have hz' : ‖z‖ < 2 * R := by
    simpa only [mem_ball, dist_eq_norm, sub_zero] using hz
  simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left] using hz'

private theorem translated_circle_traces
    {ξ z : Plane} {U : Plane → ℝ} (θ : ℝ)
    (hU : DifferentiableAt ℝ U (ξ + z)) :
    circleNormalDerivative (fun y : Plane => U (ξ + y)) z θ =
        circleNormalDerivative U (ξ + z) θ ∧
      circleTangentDerivative (fun y : Plane => U (ξ + y)) z θ =
        circleTangentDerivative U (ξ + z) θ := by
  have ht :
      HasFDerivAt (fun y : Plane => ξ + y)
        (ContinuousLinearMap.id ℝ Plane) z := by
    simpa using (hasFDerivAt_id z).const_add ξ
  have hd :
      fderiv ℝ (fun y : Plane => U (ξ + y)) z =
        fderiv ℝ U (ξ + z) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
      (hU.hasFDerivAt.comp z ht).fderiv
  have hc (i : Fin 2) :
      coordinatePartial (fun y : Plane => U (ξ + y)) i z =
        coordinatePartial U i (ξ + z) := by
    change
      fderiv ℝ (fun y : Plane => U (ξ + y)) z
          (EuclideanSpace.single i 1) =
        fderiv ℝ U (ξ + z) (EuclideanSpace.single i 1)
    rw [hd]
  constructor
  · unfold circleNormalDerivative
    rw [hc 0, hc 1]
  · unfold circleTangentDerivative
    rw [hc 0, hc 1]

private theorem translated_logPolePotential
    (ξ : Plane) (c : ℝ) (H : Plane → ℝ) :
    (fun z : Plane => logPolePotential ξ c H (ξ + z)) =
      logPolePotential 0 c (fun z : Plane => H (ξ + z)) := by
  funext z
  simp only [logPolePotential, add_sub_cancel_left, sub_zero]

private theorem translated_logPole_circle_traces
    {ξ : Plane} {r c θ : ℝ} {H : Plane → ℝ}
    (hr : 0 < r)
    (hH : DifferentiableAt ℝ H (physicalCircle ξ r θ)) :
    circleNormalDerivative
        (logPolePotential 0 c (fun z : Plane => H (ξ + z)))
        (physicalCircle 0 r θ) θ =
      circleNormalDerivative (logPolePotential ξ c H)
        (physicalCircle ξ r θ) θ ∧
    circleTangentDerivative
        (logPolePotential 0 c (fun z : Plane => H (ξ + z)))
        (physicalCircle 0 r θ) θ =
      circleTangentDerivative (logPolePotential ξ c H)
        (physicalCircle ξ r θ) θ := by
  have he :
      ξ + physicalCircle 0 r θ = physicalCircle ξ r θ := by
    simp only [physicalCircle_eq_circle, zero_add]
  have hx : physicalCircle ξ r θ ≠ ξ := by
    have hn :
        ‖physicalCircle ξ r θ - ξ‖ = r := by
      simpa only [physicalCircle_eq_circle, dist_eq_norm] using
        circlePoint_dist ξ hr.le θ
    intro h
    rw [h, sub_self, norm_zero] at hn
    linarith
  have hU :
      DifferentiableAt ℝ (logPolePotential ξ c H)
        (physicalCircle ξ r θ) := by
    exact
      (((hasFDerivAt_log_norm_sub hx).const_mul
        (-c / (2 * Real.pi))).add hH.hasFDerivAt).differentiableAt
  have hU' :
      DifferentiableAt ℝ (logPolePotential ξ c H)
        (ξ + physicalCircle 0 r θ) := by
    rw [he]
    exact hU
  have ht := translated_circle_traces θ hU'
  rw [translated_logPolePotential ξ c H, he] at ht
  exact ht

theorem actual_log_pole_flux_error
    {ξ : Plane} {R a b : ℝ} (hR : 0 < R)
    {H J : Plane → ℝ}
    (hH : ContDiffOn ℝ 1 H (ball ξ (2 * R)))
    (hJ : ContDiffOn ℝ 1 J (ball ξ (2 * R))) :
    ∃ K > 0, ∀ r : ℝ, 0 < r → r ≤ R →
      |(∫ θ in -Real.pi..Real.pi, r ^ 2 *
        (circleNormalDerivative (logPolePotential ξ (2 * Real.pi * a) H)
            (physicalCircle ξ r θ) θ *
          circleNormalDerivative (logPolePotential ξ (2 * Real.pi * b) J)
            (physicalCircle ξ r θ) θ -
          circleTangentDerivative (logPolePotential ξ (2 * Real.pi * a) H)
            (physicalCircle ξ r θ) θ *
          circleTangentDerivative (logPolePotential ξ (2 * Real.pi * b) J)
            (physicalCircle ξ r θ) θ)) -
        2 * Real.pi * a * b| ≤
      2 * Real.pi * (r * (|a| + |b|) * K + 2 * r ^ 2 * K ^ 2) := by
  obtain ⟨K, hK, hbound⟩ :=
    RadialPower.ReversePohozaev.actual_log_pole_flux_error
      (a := a) (b := b) hR
      (translated_contDiffOn hH) (translated_contDiffOn hJ)
  refine ⟨K, hK, ?_⟩
  intro r hr hrR
  have hx (θ : ℝ) :
      physicalCircle ξ r θ ∈ ball ξ (2 * R) := by
    apply mem_ball.mpr
    rw [physicalCircle_eq_circle]
    have hd := circlePoint_dist ξ hr.le θ
    rw [hd]
    linarith
  have hHD (θ : ℝ) :
      DifferentiableAt ℝ H (physicalCircle ξ r θ) :=
    (hH.differentiableOn (by norm_num)).differentiableAt
      (isOpen_ball.mem_nhds (hx θ))
  have hJD (θ : ℝ) :
      DifferentiableAt ℝ J (physicalCircle ξ r θ) :=
    (hJ.differentiableOn (by norm_num)).differentiableAt
      (isOpen_ball.mem_nhds (hx θ))
  have htrH (θ : ℝ) :=
    translated_logPole_circle_traces
      (c := 2 * Real.pi * a) hr (hHD θ)
  have htrJ (θ : ℝ) :=
    translated_logPole_circle_traces
      (c := 2 * Real.pi * b) hr (hJD θ)
  have heq :
      (fun θ : ℝ => r ^ 2 *
        (circleNormalDerivative
            (logPolePotential 0 (2 * Real.pi * a)
              (fun z : Plane => H (ξ + z)))
            (physicalCircle 0 r θ) θ *
          circleNormalDerivative
            (logPolePotential 0 (2 * Real.pi * b)
              (fun z : Plane => J (ξ + z)))
            (physicalCircle 0 r θ) θ -
          circleTangentDerivative
            (logPolePotential 0 (2 * Real.pi * a)
              (fun z : Plane => H (ξ + z)))
            (physicalCircle 0 r θ) θ *
          circleTangentDerivative
            (logPolePotential 0 (2 * Real.pi * b)
              (fun z : Plane => J (ξ + z)))
            (physicalCircle 0 r θ) θ)) =
      (fun θ : ℝ => r ^ 2 *
        (circleNormalDerivative (logPolePotential ξ (2 * Real.pi * a) H)
            (physicalCircle ξ r θ) θ *
          circleNormalDerivative (logPolePotential ξ (2 * Real.pi * b) J)
            (physicalCircle ξ r θ) θ -
          circleTangentDerivative (logPolePotential ξ (2 * Real.pi * a) H)
            (physicalCircle ξ r θ) θ *
          circleTangentDerivative (logPolePotential ξ (2 * Real.pi * b) J)
            (physicalCircle ξ r θ) θ)) := by
    funext θ
    rw [(htrH θ).1, (htrJ θ).1, (htrH θ).2, (htrJ θ).2]
  have hi := congrArg
    (fun f : ℝ → ℝ => ∫ θ in -Real.pi..Real.pi, f θ) heq
  have hb := hbound r hr hrR
  rw [hi] at hb
  exact hb

end PlanarPDE.AllPathSourceRobin
