import NecessaryTightnessLogMatching
import NecessaryActualAmplitudeLimits
import NecessaryExtendedTightness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.LocalDefects
local notation "E" => EuclideanSpace ℝ (Fin 2)

def entireSourceMass (W : E → ℝ) : ℝ := (∫ x, Real.exp (W x))/(2*Real.pi)

namespace PositiveLocalSequence
variable {D : PlanarPDE.Domain}

/-- Actual-sequence necessity up to the independent entire-profile
classification step. Every mass, logarithmic moment, radius and amplitude
in this statement belongs to the same solution sequence. This does not
assert the mass hyperbola or synchronization classification. -/
theorem actual_preclassification_matching (s : PositiveLocalSequence D)
    {U V : E → ℝ} (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hu : ∀ K : ℝ, TendstoUniformlyOn s.U U atTop (closedBall (0 : E) K))
    (hv : ∀ K : ℝ, TendstoUniformlyOn s.V V atTop (closedBall (0 : E) K))
    (hu2 : ∀ x, Tendsto (fun n => iteratedFDeriv ℝ 2 (s.U n) x) atTop
      (𝓝 (iteratedFDeriv ℝ 2 U x)))
    (hv2 : ∀ x, Tendsto (fun n => iteratedFDeriv ℝ 2 (s.V n) x) atTop
      (𝓝 (iteratedFDeriv ℝ 2 V x)))
    (ht : s.ExtendedOrdinaryTightness)
    (hbu : Tendsto s.boundaryU atTop (𝓝 0))
    (hbv : Tendsto s.boundaryV atTop (𝓝 0)) :
    Integrable (fun x => Real.exp (V x)) ∧ Integrable (fun x => Real.exp (U x)) ∧
    0 < entireSourceMass V ∧ 0 < entireSourceMass U ∧
    (∀ x, -Laplacian.laplacian U x = Real.exp (V x) ∧
      -Laplacian.laplacian V x = Real.exp (U x)) ∧
    Tendsto (fun n => s.q n/s.p n) atTop (𝓝 (entireSourceMass V/entireSourceMass U)) ∧
    Tendsto (fun n => s.logScale n/s.p n) atTop (𝓝 (1/entireSourceMass U)) ∧
    Tendsto s.A atTop (𝓝 (Real.exp (2/entireSourceMass V))) ∧
    Tendsto s.B atTop (𝓝 (Real.exp (2/entireSourceMass U))) ∧
    Tendsto (fun n => (s.solution n).u (s.ξ n)) atTop
      (𝓝 (Real.exp (2/entireSourceMass V))) ∧
    Tendsto (fun n => (s.solution n).v (s.ξ n)) atTop
      (𝓝 (Real.exp (2/entireSourceMass U))) := by
  have ht' := s.ordinary_tightness_of_extended ht
  obtain ⟨hIV,hIU,hmU,hmV⟩ :=
    s.actual_mass_limits_of_tightness hU.continuous hV.continuous hu hv ht'
  have ha : 0 < entireSourceMass V := by
    apply div_pos _ (by positivity : 0 < 2*Real.pi)
    exact integral_pos_of_integrable_nonneg_nonzero
      (Real.continuous_exp.comp hV.continuous) hIV
      (fun x => (Real.exp_pos (V x)).le) (Real.exp_ne_zero (V 0))
  have hb : 0 < entireSourceMass U := by
    apply div_pos _ (by positivity : 0 < 2*Real.pi)
    exact integral_pos_of_integrable_nonneg_nonzero
      (Real.continuous_exp.comp hU.continuous) hIU
      (fun x => (Real.exp_pos (U x)).le) (Real.exp_ne_zero (U 0))
  have hu0 : ∀ x, Tendsto (fun n => s.U n x) atTop (𝓝 (U x)) := by
    intro x
    exact (hu (‖x‖+1)).tendsto_at (by simp only [mem_closedBall,dist_zero_right]; linarith)
  have hv0 : ∀ x, Tendsto (fun n => s.V n x) atTop (𝓝 (V x)) := by
    intro x
    exact (hv (‖x‖+1)).tendsto_at (by simp only [mem_closedBall,dist_zero_right]; linarith)
  have hwhole := s.actual_entire_limit hu0 hv0 hu2 hv2
  obtain ⟨hju,hjv⟩ := s.ordinary_tightness_log_moments
    hU.continuous hV.continuous hu hv ht'
  have hscales := s.actual_scale_ratio_limits hmU hmV (hu0 0) (hv0 0) hbu hbv hju hjv hb.ne'
  obtain ⟨hA,hB⟩ := s.actual_amplitudes_from_scale_limits ha hb hscales.1 hscales.2.1
  have hcenters := s.actual_center_values_from_amplitudes hA hB (hu0 0) (hv0 0)
  exact ⟨hIV,hIU,ha,hb,hwhole,hscales.2.2.1,hscales.2.2.2,hA,hB,hcenters⟩

end PositiveLocalSequence
end RadialPower.LocalDefects
