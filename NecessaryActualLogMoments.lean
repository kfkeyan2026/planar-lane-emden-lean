import NecessaryTruncatedSources
import NecessaryEventualTightness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.LocalDefects
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem signed_log_moment_limit_of_absolute
    {f : ℕ → E → ℝ} {R L : ℕ → ℝ}
    (hfn : ∀ n x, 0 ≤ f n x) (hL : Tendsto L atTop atTop)
    (hab : Tendsto (fun n => (∫ x in ball (0 : E) (R n),
      |Real.log ‖x‖| * f n x)/L n) atTop (𝓝 0)) :
    Tendsto (fun n => (∫ x in ball (0 : E) (R n),
      Real.log ‖x‖ * f n x)/L n) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ hab
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  calc
    |∫ x in ball (0 : E) (R n), Real.log ‖x‖ * f n x| ≤
        ∫ x in ball (0 : E) (R n), |Real.log ‖x‖ * f n x| :=
      abs_integral_le_integral_abs
    _ = ∫ x in ball (0 : E) (R n), |Real.log ‖x‖| * f n x := by
      congr 1
      funext x
      rw [abs_mul,abs_of_nonneg (hfn n x)]

namespace PositiveLocalSequence
variable {D : PlanarPDE.Domain}

/-- All regularity, positivity, radius growth and signed moment objects
come from this one actual solution sequence. Only intermediate ordinary
core/mass bounds and unweighted tail tightness remain explicit inputs. -/
theorem actual_log_moments_vanish (s : PositiveLocalSequence D)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hcore : ∀ᶠ n in atTop, ∀ x∈ball (0 : E) 1,
      sourceU s n x ≤ C ∧ sourceV s n x ≤ C)
    (hmass : ∀ᶠ n in atTop,
      (∫ x in ball (0 : E) (s.radius n), sourceU s n x) ≤ M ∧
      (∫ x in ball (0 : E) (s.radius n), sourceV s n x) ≤ M)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 1 ≤ K ∧
      ∀ᶠ n in atTop,
      (∫ x in {x : E | K < ‖x‖ ∧ ‖x‖ < s.radius n}, sourceU s n x) ≤ ε ∧
      (∫ x in {x : E | K < ‖x‖ ∧ ‖x‖ < s.radius n}, sourceV s n x) ≤ ε) :
    Tendsto (fun n => s.logMomentU n/s.logScale n) atTop (𝓝 0) ∧
    Tendsto (fun n => s.logMomentV n/s.logScale n) atTop (𝓝 0) := by
  obtain ⟨hL,_,hR,hlogR⟩ := s.scales_diverge
  have hu : Tendsto (fun n => (∫ x in ball (0 : E) (s.radius n),
      |Real.log ‖x‖| * sourceU s n x)/s.logScale n) atTop (𝓝 0) := by
    apply normalized_log_moment_of_eventual_tightness hC hM hL hR hlogR
      (fun n => (s.truncated_sources_measurable n).1)
      (fun n => (s.truncated_sources_nonneg n).1)
      (fun n => (s.truncated_sources_integrable n).1.integrableOn)
      (fun n => (s.absolute_log_sources_integrable n).1)
      (hcore.mono (fun _ hn x hx => (hn x hx).1))
      (hmass.mono (fun _ hn => hn.1))
    intro ε hε
    obtain ⟨K,hK,h⟩ := htight ε hε
    exact ⟨K,hK,h.mono (fun _ hn => hn.1)⟩
  have hv : Tendsto (fun n => (∫ x in ball (0 : E) (s.radius n),
      |Real.log ‖x‖| * sourceV s n x)/s.logScale n) atTop (𝓝 0) := by
    apply normalized_log_moment_of_eventual_tightness hC hM hL hR hlogR
      (fun n => (s.truncated_sources_measurable n).2)
      (fun n => (s.truncated_sources_nonneg n).2)
      (fun n => (s.truncated_sources_integrable n).2.integrableOn)
      (fun n => (s.absolute_log_sources_integrable n).2)
      (hcore.mono (fun _ hn x hx => (hn x hx).2))
      (hmass.mono (fun _ hn => hn.2))
    intro ε hε
    obtain ⟨K,hK,h⟩ := htight ε hε
    exact ⟨K,hK,h.mono (fun _ hn => hn.2)⟩
  constructor
  · apply (signed_log_moment_limit_of_absolute
      (fun n => (s.truncated_sources_nonneg n).1) hL hu).congr
    intro n
    congr 1
    exact setIntegral_congr_fun measurableSet_ball (fun x hx => by
      rw [s.sourceU_eq n hx])
  · apply (signed_log_moment_limit_of_absolute
      (fun n => (s.truncated_sources_nonneg n).2) hL hv).congr
    intro n
    congr 1
    exact setIntegral_congr_fun measurableSet_ball (fun x hx => by
      rw [s.sourceV_eq n hx])

end PositiveLocalSequence
end RadialPower.LocalDefects
