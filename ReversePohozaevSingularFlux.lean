import ReversePohozaevBoundary
import ReversePohozaevLogTraces
import ReversePohozaevC1Traces

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Metric
open scoped ContDiff

namespace RadialPower.ReversePohozaev

open RadialPower.ReducedEquations RadialPower.ProjectedLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem actual_log_pole_flux_error {R a b : ℝ} (hR : 0 < R)
    {H J : Plane → ℝ} (hH : ContDiffOn ℝ 1 H (ball 0 (2 * R)))
    (hJ : ContDiffOn ℝ 1 J (ball 0 (2 * R))) :
    ∃ K > 0, ∀ r : ℝ, 0 < r → r ≤ R →
      |(∫ θ in -Real.pi..Real.pi, r ^ 2 *
        (circleNormalDerivative (logPolePotential 0 (2 * Real.pi * a) H)
            (physicalCircle 0 r θ) θ *
          circleNormalDerivative (logPolePotential 0 (2 * Real.pi * b) J)
            (physicalCircle 0 r θ) θ -
          circleTangentDerivative (logPolePotential 0 (2 * Real.pi * a) H)
            (physicalCircle 0 r θ) θ *
          circleTangentDerivative (logPolePotential 0 (2 * Real.pi * b) J)
            (physicalCircle 0 r θ) θ)) -
        2 * Real.pi * a * b| ≤
      2 * Real.pi * (r * (|a| + |b|) * K + 2 * r ^ 2 * K ^ 2) := by
  obtain ⟨KH, hKH, hHB⟩ := c1_circle_traces_bounded hR hH
  obtain ⟨KJ, hKJ, hJB⟩ := c1_circle_traces_bounded hR hJ
  refine ⟨KH + KJ, by positivity, ?_⟩
  intro r hr hrR
  obtain ⟨⟨hHn, hHt⟩, hHb⟩ := hHB r hr hrR
  obtain ⟨⟨hJn, hJt⟩, hJb⟩ := hJB r hr hrR
  have hx (θ : ℝ) : physicalCircle 0 r θ ∈ ball (0 : Plane) (2 * R) := by
    rw [physicalCircle_eq_circle]
    apply mem_ball.mpr
    rw [dist_eq_norm]
    have hd := circlePoint_dist (0 : Plane) hr.le θ
    exact lt_of_le_of_lt hd.le (by linarith)
  have hHD (θ : ℝ) : DifferentiableAt ℝ H (physicalCircle 0 r θ) :=
    (hH.differentiableOn (by norm_num)).differentiableAt
      (isOpen_ball.mem_nhds (hx θ))
  have hJD (θ : ℝ) : DifferentiableAt ℝ J (physicalCircle 0 r θ) :=
    (hJ.differentiableOn (by norm_num)).differentiableAt
      (isOpen_ball.mem_nhds (hx θ))
  have htrH (θ : ℝ) :=
    logarithmic_pole_circle_traces (a := a) hr (hHD θ)
  have htrJ (θ : ℝ) :=
    logarithmic_pole_circle_traces (a := b) hr (hJD θ)
  have heq :
      (fun θ : ℝ => r ^ 2 *
        (circleNormalDerivative (logPolePotential 0 (2 * Real.pi * a) H)
            (physicalCircle 0 r θ) θ *
          circleNormalDerivative (logPolePotential 0 (2 * Real.pi * b) J)
            (physicalCircle 0 r θ) θ -
          circleTangentDerivative (logPolePotential 0 (2 * Real.pi * a) H)
            (physicalCircle 0 r θ) θ *
          circleTangentDerivative (logPolePotential 0 (2 * Real.pi * b) J)
            (physicalCircle 0 r θ) θ)) =
      (fun θ : ℝ => r ^ 2 *
        ((-a / r + circleNormalDerivative H (physicalCircle 0 r θ) θ) *
          (-b / r + circleNormalDerivative J (physicalCircle 0 r θ) θ) -
          circleTangentDerivative H (physicalCircle 0 r θ) θ *
          circleTangentDerivative J (physicalCircle 0 r θ) θ)) := by
    funext θ
    rw [(htrH θ).1, (htrJ θ).1, (htrH θ).2, (htrJ θ).2]
  have hi := congrArg
    (fun f : ℝ → ℝ => ∫ θ in -Real.pi..Real.pi, f θ) heq
  rw [hi]
  apply integrated_singular_cross_flux_error hr (by positivity)
    (fun θ => circleNormalDerivative H (physicalCircle 0 r θ) θ)
    (fun θ => circleNormalDerivative J (physicalCircle 0 r θ) θ)
    (fun θ => circleTangentDerivative H (physicalCircle 0 r θ) θ)
    (fun θ => circleTangentDerivative J (physicalCircle 0 r θ) θ)
    hHn.continuousOn hJn.continuousOn hHt.continuousOn hJt.continuousOn
  intro θ _
  obtain ⟨hnH, htH⟩ := hHb θ
  obtain ⟨hnJ, htJ⟩ := hJb θ
  exact ⟨hnH.trans (by linarith), hnJ.trans (by linarith),
    htH.trans (by linarith), htJ.trans (by linarith)⟩

end RadialPower.ReversePohozaev
