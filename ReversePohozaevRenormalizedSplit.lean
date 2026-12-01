import ReversePohozaevRenormalizedTailHarmonic
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Set Filter MeasureTheory Metric DifferentialGeometry.Analysis
open scoped Topology

namespace RadialPower.ReversePohozaev

private theorem integral_closedBall_eq_ball
    (g : ℂ → ℝ) (r : ℝ) :
    (∫ y in closedBall (0 : ℂ) r, g y) =
      ∫ y in ball (0 : ℂ) r, g y := by
  apply setIntegral_congr_set
    (f := g) (s := closedBall (0 : ℂ) r) (t := ball (0 : ℂ) r)
  have he : ∀ᵐ x : ℂ ∂volume, x ∉ sphere (0 : ℂ) r :=
    measure_eq_zero_iff_ae_notMem.mp
      (Measure.addHaar_sphere volume (0 : ℂ) r)
  filter_upwards [he] with x hx
  simp only [mem_sphere] at hx
  change (dist x 0 ≤ r) = (dist x 0 < r)
  exact propext
    ⟨fun h => lt_of_le_of_ne h hx, fun h => h.le⟩

private theorem compl_closedBall_eq_T_R (R : ℝ) :
    (closedBall (0 : ℂ) (2 * R))ᶜ = T_R R := by
  ext y
  change (¬ dist y 0 ≤ 2 * R) ↔ 2 * R < ‖y‖
  rw [dist_zero_right]
  exact not_le

/-- The exact local and far decomposition of the renormalized potential. -/
theorem renormalizedLogPotential_eq_local_add_reference_sub_tail
    {f : ℂ → ℝ} (hf_cont : Continuous f) (hf_int : Integrable f)
    {R : ℝ} (_hR : 0 < R) (z : ℂ) :
    renormalizedLogPotential f z =
      logarithmicPotential ((ball (0 : ℂ) (2 * R)).indicator f) z +
        (2 * Real.pi)⁻¹ *
          (∫ y in ball (0 : ℂ) (2 * R),
            f y * Real.log (1 + ‖y‖)) -
        (2 * Real.pi)⁻¹ * renormalizedLogTail f R z := by
  have hkernel :
      Integrable
        (fun y : ℂ =>
          f y * (Real.log ‖z - y‖ - Real.log (1 + ‖y‖))) :=
    integrable_renormalized_log_kernel hf_cont hf_int z

  have hreference_cont :
      Continuous (fun y : ℂ => f y * Real.log (1 + ‖y‖)) := by
    apply hf_cont.mul
    apply (continuous_const.add continuous_norm).log
    intro y
    exact ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖y‖)

  have hreference_closed :
      IntegrableOn
        (fun y : ℂ => f y * Real.log (1 + ‖y‖))
        (closedBall (0 : ℂ) (2 * R)) :=
    hreference_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) (2 * R))

  have hreference_ball :
      IntegrableOn
        (fun y : ℂ => f y * Real.log (1 + ‖y‖))
        (ball (0 : ℂ) (2 * R)) :=
    hreference_closed.mono_set ball_subset_closedBall

  have hkernel_ball :
      IntegrableOn
        (fun y : ℂ =>
          f y * (Real.log ‖z - y‖ - Real.log (1 + ‖y‖)))
        (ball (0 : ℂ) (2 * R)) :=
    hkernel.restrict

  have hlog_ball :
      IntegrableOn
        (fun y : ℂ => f y * Real.log ‖z - y‖)
        (ball (0 : ℂ) (2 * R)) := by
    have hadd := hkernel_ball.add hreference_ball
    have heq :
        (fun y : ℂ =>
          f y * (Real.log ‖z - y‖ - Real.log (1 + ‖y‖)) +
            f y * Real.log (1 + ‖y‖)) =
        (fun y : ℂ => f y * Real.log ‖z - y‖) := by
      funext y
      ring
    change IntegrableOn
      (fun y : ℂ =>
        f y * (Real.log ‖z - y‖ - Real.log (1 + ‖y‖)) +
          f y * Real.log (1 + ‖y‖))
      (ball (0 : ℂ) (2 * R)) at hadd
    rw [heq] at hadd
    exact hadd

  have hlocal :
      (∫ y in ball (0 : ℂ) (2 * R),
        f y * (Real.log ‖z - y‖ - Real.log (1 + ‖y‖))) =
      (∫ y in ball (0 : ℂ) (2 * R),
        f y * Real.log ‖z - y‖) -
      (∫ y in ball (0 : ℂ) (2 * R),
        f y * Real.log (1 + ‖y‖)) := by
    simp only [mul_sub]
    exact integral_sub hlog_ball hreference_ball

  have hsplit :
      (∫ y : ℂ,
        f y * (Real.log ‖z - y‖ - Real.log (1 + ‖y‖))) =
      (∫ y in ball (0 : ℂ) (2 * R),
        f y * (Real.log ‖z - y‖ - Real.log (1 + ‖y‖))) +
      renormalizedLogTail f R z := by
    calc
      _ =
          (∫ y in closedBall (0 : ℂ) (2 * R),
            f y * (Real.log ‖z - y‖ - Real.log (1 + ‖y‖))) +
          (∫ y in (closedBall (0 : ℂ) (2 * R))ᶜ,
            f y * (Real.log ‖z - y‖ - Real.log (1 + ‖y‖))) :=
        (integral_add_compl
          (isClosed_closedBall.measurableSet) hkernel).symm
      _ = _ := by
        rw [integral_closedBall_eq_ball, compl_closedBall_eq_T_R]
        rfl

  have hindicator :
      (∫ y : ℂ,
        (ball (0 : ℂ) (2 * R)).indicator f y *
          Real.log ‖z - y‖) =
      ∫ y in ball (0 : ℂ) (2 * R),
        f y * Real.log ‖z - y‖ := by
    calc
      _ =
          ∫ y : ℂ,
            (ball (0 : ℂ) (2 * R)).indicator
              (fun w : ℂ => f w * Real.log ‖z - w‖) y := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun y => by
          by_cases hy : y ∈ ball (0 : ℂ) (2 * R)
          · simp only [Set.indicator_of_mem hy]
          · simp only [Set.indicator_of_notMem hy, zero_mul])
      _ = _ := by
        rw [integral_indicator measurableSet_ball]

  have hNewton :
      logarithmicPotential ((ball (0 : ℂ) (2 * R)).indicator f) z =
      -(2 * Real.pi)⁻¹ *
        (∫ y in ball (0 : ℂ) (2 * R),
          f y * Real.log ‖z - y‖) := by
    unfold logarithmicPotential
    rw [hindicator, one_div]

  rw [hNewton, renormalizedLogPotential, hsplit, hlocal]
  ring

end RadialPower.ReversePohozaev
