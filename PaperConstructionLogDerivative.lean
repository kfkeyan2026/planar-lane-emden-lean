import PaperConstructionParameterDifferential
import MatchingGreenLogTaylor

/-! Port of R56 MatchingGreenHarmonicDerivative to the actual original-C2 Perron harmonic lift.
The R56 boundary Taylor and finite-dimensional linear proofs are retained;
no domain Schauder or higher boundary regularity assumption is used. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower.MatchingGreen PlanarPDE.NormalizedBoundary
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The concrete logarithmic family has an actual pole derivative in the
uniform norm on the entire closed domain. -/
theorem localLogHarmonic_hasFDerivAt {Ω : Set V} [CompactSpace (closure Ω)]
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (ξ₀ : V) {d : ℝ} (hd : 0 < d) {ξ : V} (hξ : ξ ∈ ball ξ₀ (d/16)) :
    HasFDerivAt (fun q => liftingMap hΩ hΩb hgraph (localLogDataFamily ξ₀ hd q))
      (liftingDifferential hΩ hΩb hgraph (localLogPoleDifferential ξ₀ hd ξ
        (Metric.ball_subset_ball (by linarith) hξ))) ξ := by
  have hξ8 : ξ ∈ ball ξ₀ (d/8) := Metric.ball_subset_ball (by linarith) hξ
  obtain ⟨C,hC,hb⟩ := localLogLifting_boundary_quadratic hΩb ξ₀ hd
  apply hasFDerivAt_lifting_of_boundary_quadratic hΩ hΩb hgraph
    (localLogDataFamily ξ₀ hd) (localLogPoleDifferential ξ₀ hd ξ hξ8) ξ hC.le
  have hadd : Tendsto (fun h : V => ξ+h) (𝓝 0) (𝓝 ξ) := by
    have hh : Continuous (fun h : V => ξ+h) := continuous_const.add continuous_id
    simpa only [add_zero] using hh.tendsto (0 : V)
  filter_upwards [hadd.eventually (isOpen_ball.mem_nhds hξ)] with h hh
  have hh8 : ξ+h ∈ ball ξ₀ (d/8) := Metric.ball_subset_ball (by linarith) hh
  intro x hx
  have he := hb ξ hξ (ξ+h) hh x hx
  change ‖(localLogDataFamily ξ₀ hd (ξ+h) : V → ℝ) x-
    (localLogDataFamily ξ₀ hd ξ : V → ℝ) x-
      fderiv ℝ (localLogLifting ξ₀ d hd) (ξ,x) (h,0)‖ ≤ C*‖h‖^2
  rw [localLogDataFamily_apply ξ₀ hd hh8,localLogDataFamily_apply ξ₀ hd hξ8]
  simpa only [add_sub_cancel_left] using he

end PlanarArxiv.Construction
