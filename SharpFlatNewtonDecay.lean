import SharpOddNewtonSource
import SharpNewtonFarCancellation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Schauder

theorem supportedHolder_odd_source_L1 {α : ℝ≥0} {S : ℝ} (hα : 0<α)
    (f : FlatHolderData α S) :
    (∫ z : ℂ,‖oddReflection (fun w=>f.1 w) z‖)≤
      (volume (closedBall (0:ℂ) S)).toReal*‖f‖ := by
  obtain ⟨hi,hs,hb,_⟩ := supportedHolder_odd_source hα f
  let B := closedBall (0:ℂ) S
  have hBi : Integrable (B.indicator (fun _ : ℂ=>‖f‖)) :=
    (integrableOn_const (isCompact_closedBall (0:ℂ) S).measure_ne_top).integrable_indicator
      isClosed_closedBall.measurableSet
  have hm : ∀ z : ℂ,‖oddReflection (fun w=>f.1 w) z‖≤B.indicator (fun _=>‖f‖) z := by
    intro z
    by_cases hz : z∈B
    · rw [Set.indicator_of_mem hz]
      simpa only [Real.norm_eq_abs] using hb z
    · rw [Set.indicator_of_notMem hz,hs z hz,norm_zero]
  have he := integral_mono hi.norm hBi hm
  simpa only [integral_indicator_const ‖f‖ isClosed_closedBall.measurableSet,
    smul_eq_mul,Measure.real,B] using he

/-- The same literal flat Newton potential has genuine inverse-radius decay.
The zero mass and finite source integral are derived from its supported datum. -/
theorem flatNewtonPotential_far_bound {α : ℝ≥0} {S : ℝ}
    (hα : 0<α) (hS : 0<S) (f : FlatHolderData α S)
    {z : ℂ} (hz : 2*S≤‖z‖) :
    |flatNewtonPotential f z|≤
      (S/(Real.pi*‖z‖))*(volume (closedBall (0:ℂ) S)).toReal*‖f‖ := by
  obtain ⟨hi,hs,_,hm⟩ := supportedHolder_odd_source hα f
  have hb := (zero_mass_logarithmicPotential_far_bound hS hi hs hm hz).2
  have hl := supportedHolder_odd_source_L1 hα f
  have hc : 0≤S/(Real.pi*‖z‖) := by positivity
  exact hb.trans ((mul_le_mul_of_nonneg_left hl hc).trans_eq (by ring))

end RadialPower.SharpSchauder
