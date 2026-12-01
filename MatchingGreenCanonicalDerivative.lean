import MatchingGreenHarmonicDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The accepted canonical regular part, bundled on the actual closed domain.
The outside-domain value only makes the parameter function total. -/
def regularPartMap {Ω : Set V} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) (ξ : V) : C(closure Ω,ℝ) := by
  classical
  exact if hξ : ξ ∈ Ω then
    ⟨fun x => greenRegularPart hΩ hΩb hgraph ξ hξ x,
      (greenRegularPart_spec hΩ hΩb hgraph ξ hξ).1.continuousOn.domRestrict⟩
    else 0

theorem regularPartMap_apply {Ω : Set V} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {ξ : V} (hξ : ξ ∈ Ω) (x : closure Ω) :
    regularPartMap hΩ hΩb hgraph ξ x=greenRegularPart hΩ hΩb hgraph ξ hξ x := by
  simp [regularPartMap,hξ]

/-- One common pole neighborhood identifies the total canonical family with
the concrete differentiable lifting family. -/
theorem regularPartMap_local_eq {Ω : Set V} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {ξ₀ : V} {d : ℝ} (hd : 0 < d) (hball : ball ξ₀ d ⊆ Ω)
    {ξ : V} (hξ : ξ ∈ ball ξ₀ (d/8)) :
    regularPartMap hΩ hΩb hgraph ξ =
      liftingMap hΩ hΩb hgraph (localLogDataFamily ξ₀ hd ξ) := by
  have hξΩ : ξ ∈ Ω := hball (Metric.ball_subset_ball (by linarith) hξ)
  have hdata : EqOn (localLogDataFamily ξ₀ hd ξ : V → ℝ)
      (fun x => Real.log (1/‖x-ξ‖)/(2*Real.pi)) (frontier Ω) := by
    intro x hx
    rw [localLogDataFamily_apply ξ₀ hd hξ]
    exact localLogLifting_boundary hΩ hd hball ξ hx
  have he := lifting_eq_greenRegularPart hΩ hΩb hgraph (localLogDataFamily ξ₀ hd ξ) hξΩ hdata
  ext x
  rw [regularPartMap_apply hΩ hΩb hgraph hξΩ]
  exact (he x.property).symm

/-- Actual pole differentiation of the original canonical Green regular part,
in the uniform norm on the whole closure. -/
theorem regularPartMap_differentiableOn {Ω : Set V} [CompactSpace (closure Ω)]
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) :
    DifferentiableOn ℝ (regularPartMap hΩ hΩb hgraph) Ω := by
  intro ξ hξ
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hΩ ξ hξ
  have hξ16 : ξ ∈ ball ξ (d/16) := mem_ball_self (by positivity)
  have hD := localLogHarmonic_hasFDerivAt hΩ hΩb hgraph ξ hd hξ16
  have he : regularPartMap hΩ hΩb hgraph =ᶠ[𝓝 ξ]
      (fun q => liftingMap hΩ hΩb hgraph (localLogDataFamily ξ hd q)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < d/8))] with q hq
    exact regularPartMap_local_eq hΩ hΩb hgraph hd hball hq
  exact (hD.congr_of_eventuallyEq he).differentiableAt.differentiableWithinAt

end RadialPower.MatchingGreen
