import MatchingGreenSpatialGradientContinuity
import MatchingGreenEvaluationContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Set V} [CompactSpace (closure Ω)]

omit [CompactSpace (closure Ω)] in
theorem localLogHarmonic_spatial_differentiableAt
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (ξ₀ : V) {d : ℝ} (hd : 0 < d) (ξ : V) {x : V} (hx : x ∈ Ω) :
    DifferentiableAt ℝ (lifting hΩ hΩb hgraph (localLogDataFamily ξ₀ hd ξ)) x := by
  exact (((lifting_spec hΩ hΩb hgraph (localLogDataFamily ξ₀ hd ξ)).1 x (subset_closure hx)).contDiffAt
    (mem_of_superset (hΩ.mem_nhds hx) subset_closure)).differentiableAt (by norm_num)

theorem localLogHarmonic_pole_hasFDerivAt
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (ξ₀ : V) {d : ℝ} (hd : 0 < d) {ξ : V} (hξ : ξ ∈ ball ξ₀ (d/16))
    (x : closure Ω) :
    HasFDerivAt (fun q => lifting hΩ hΩb hgraph (localLogDataFamily ξ₀ hd q) x)
      ((ContinuousMap.evalCLM ℝ x).comp
        (localLogHarmonicDerivativeFamily hΩ hΩb hgraph ξ₀ hd ξ)) ξ := by
  have hξ8 : ξ ∈ ball ξ₀ (d/8) := Metric.ball_subset_ball (by linarith) hξ
  have hD := localLogHarmonic_hasFDerivAt hΩ hΩb hgraph ξ₀ hd hξ
  dsimp only [localLogHarmonicDerivativeFamily]
  rw [dif_pos hξ8]
  exact (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp ξ hD

/-- Joint continuity of the actual spatial partial derivative. -/
theorem localLogHarmonic_spatial_derivative_continuousOn
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (ξ₀ : V) {d : ℝ} (hd : 0 < d) :
    ContinuousOn (fun z : V × V =>
      fderiv ℝ (lifting hΩ hΩb hgraph (localLogDataFamily ξ₀ hd z.2)) z.1)
      (Ω ×ˢ ball ξ₀ (d/16)) := by
  let T := Ω ×ˢ ball ξ₀ (d/16)
  have hq : Continuous (fun z : T => (z : V × V).2) := continuous_snd.comp continuous_subtype_val
  have hx : Continuous (fun z : T => (⟨(z : V × V).1,subset_closure z.property.1⟩ : closure Ω)) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hG : Continuous (fun z : T =>
      liftingGradientMap hΩ hΩb hgraph (localLogDataFamily ξ₀ hd (z : V × V).2)) :=
    (localLogHarmonicGradient_continuousOn hΩ hΩb hgraph ξ₀ hd).comp_continuous hq
      (fun z => z.property.2)
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (hG.eval hx).congr
  intro z
  change fderivWithin ℝ (lifting hΩ hΩb hgraph (localLogDataFamily ξ₀ hd (z : V × V).2))
    (closure Ω) (z : V × V).1 = _
  exact fderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds z.property.1) subset_closure)

/-- Joint continuity of the actual pole partial derivative, using a
finite-dimensional pointwise-to-operator continuity theorem. -/
theorem localLogHarmonic_pole_derivative_continuousOn
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (ξ₀ : V) {d : ℝ} (hd : 0 < d) :
    ContinuousOn (fun z : V × V =>
      fderiv ℝ (fun q => lifting hΩ hΩb hgraph (localLogDataFamily ξ₀ hd q) z.1) z.2)
      (Ω ×ˢ ball ξ₀ (d/16)) := by
  let T := Ω ×ˢ ball ξ₀ (d/16)
  have hq : Continuous (fun z : T => (z : V × V).2) := continuous_snd.comp continuous_subtype_val
  have hx : Continuous (fun z : T => (⟨(z : V × V).1,subset_closure z.property.1⟩ : closure Ω)) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hc := continuousOn_evaluated_parameter_derivative
    (localLogHarmonicDerivativeFamily_continuousOn hΩ hΩb hgraph ξ₀ hd)
  have he := hc.comp_continuous (hq.prodMk hx) (fun z => ⟨z.property.2,mem_univ _⟩)
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply he.congr
  intro z
  exact (localLogHarmonic_pole_hasFDerivAt hΩ hΩb hgraph ξ₀ hd z.property.2
    ⟨(z : V × V).1,subset_closure z.property.1⟩).fderiv.symm

end RadialPower.MatchingGreen
