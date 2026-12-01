import SharpFlatNewtonJetMap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Schauder

/-- The actual reflected source has zero total mass. This identity also holds
for the totalized integral, but the source interface below separately proves
the integrability needed in the Newton cancellation argument. -/
theorem integral_oddReflection_eq_zero (f : ℂ → ℝ) :
    (∫ z : ℂ,oddReflection f z)=0 := by
  have hc := Complex.conjLIE.measurePreserving.integral_comp
    Complex.conjLIE.toHomeomorph.measurableEmbedding (oddReflection f)
  have he : (fun z=>oddReflection f (Complex.conjLIE z))=
      fun z=>-oddReflection f z := funext (oddReflection_conj f)
  rw [he,integral_neg] at hc
  linarith

/-- All source assumptions for the literal odd Newton potential are proved
from the supported Holder datum itself. -/
theorem supportedHolder_odd_source {α : ℝ≥0} {S : ℝ} (hα : 0<α)
    (f : FlatHolderData α S) :
    Integrable (oddReflection (fun z=>f.1 z)) ∧
    (∀ z∉closedBall (0:ℂ) S,oddReflection (fun w=>f.1 w) z=0) ∧
    (∀ z : ℂ,|oddReflection (fun w=>f.1 w) z|≤‖f‖) ∧
    (∫ z : ℂ,oddReflection (fun w=>f.1 w) z)=0 := by
  have hf := (supportedHolder_holderWith f).continuous hα
  have hi := hf.integrable_of_hasCompactSupport
    (supportedHolder_hasCompactSupport (isCompact_closedBall _ _) f) (μ:=volume)
  have hig : Integrable (oddReflection (fun z=>f.1 z)) := by
    unfold oddReflection
    exact (hi.indicator ((isOpen_lt continuous_const Complex.continuous_im).measurableSet)).sub
      ((Complex.conjLIE.measurePreserving.integrable_comp_of_integrable hi).indicator
        ((isOpen_lt Complex.continuous_im continuous_const).measurableSet))
  refine ⟨hig,?_,?_,integral_oddReflection_eq_zero _⟩
  · intro z hz
    have hz' : Complex.conjLIE z∉closedBall (0:ℂ) S := by
      simpa only [mem_closedBall,dist_zero_right,Complex.conjLIE.norm_map] using hz
    have hfz := f.2 z hz
    have hfc := f.2 (Complex.conjLIE z) hz'
    change f.1 ((starRingEnd ℂ) z)=0 at hfc
    by_cases hp : 0<z.im <;> by_cases hn : z.im<0 <;>
      simp [oddReflection,Set.indicator,hp,hn,hfz,hfc]
  · intro z
    simpa only [Real.norm_eq_abs] using
      oddReflection_norm_le_of_bound (fun w _=>norm_supportedHolder_apply_le f w) z

end RadialPower.SharpSchauder
