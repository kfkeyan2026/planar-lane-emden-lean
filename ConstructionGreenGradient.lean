import MatchingGreenSpatialGradientContinuity
import MatchingGreenJointDefinition
import MatchingGreenPoleC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

namespace RadialPower.MatchingGreen

open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {Ω : Set V}

/-- The actual spatial gradient on the full original closure, bundled as a
continuous map. The value at poles outside the domain is zero. -/
def regularPartGradientMap
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (ξ : V) : C(closure Ω, V →L[ℝ] ℝ) := by
  classical
  exact if hξ : ξ ∈ Ω then
    ⟨fun x =>
      fderivWithin ℝ
        (fun y => regularPartJoint hΩ hb hgraph (y, ξ)) (closure Ω) x,
      by
        have he :
            (fun y => regularPartJoint hΩ hb hgraph (y, ξ)) =
              greenRegularPart hΩ hb hgraph ξ hξ :=
          funext (regularPartJoint_eq_greenRegularPart hΩ hb hgraph hξ)
        rw [he]
        exact
          ((greenRegularPart_spec hΩ hb hgraph ξ hξ).1.continuousOn_fderivWithin
            (finite_C4_uniqueDiffOn_closure hΩ hb hgraph)
            (by norm_num)).domRestrict⟩
    else 0

theorem regularPartGradientMap_apply
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {ξ : V} (hξ : ξ ∈ Ω) (x : closure Ω) :
    regularPartGradientMap hΩ hb hgraph ξ x =
      fderivWithin ℝ
        (fun y => regularPartJoint hΩ hb hgraph (y, ξ)) (closure Ω) x := by
  simp [regularPartGradientMap, hξ]

/-- Equality of the canonical and lifting gradients follows from equality
of their values on the full closure. -/
theorem regularPartGradientMap_local_eq
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {ξ₀ : V} {d : ℝ} (hd : 0 < d) (hball : ball ξ₀ d ⊆ Ω)
    {ξ : V} (hξ : ξ ∈ ball ξ₀ (d / 8)) :
    regularPartGradientMap hΩ hb hgraph ξ =
      liftingGradientMap hΩ hb hgraph (localLogDataFamily ξ₀ hd ξ) := by
  have hξΩ : ξ ∈ Ω :=
    hball (Metric.ball_subset_ball (by linarith) hξ)
  have hlocal :=
    regularPartMap_local_eq hΩ hb hgraph hd hball hξ
  have he :
      EqOn (fun y => regularPartJoint hΩ hb hgraph (y, ξ))
        (lifting hΩ hb hgraph (localLogDataFamily ξ₀ hd ξ))
        (closure Ω) := by
    intro y hy
    calc
      regularPartJoint hΩ hb hgraph (y, ξ) =
          regularPartMap hΩ hb hgraph ξ ⟨y, hy⟩ :=
        regularPartJoint_eq_map hΩ hb hgraph hξΩ ⟨y, hy⟩
      _ = liftingMap hΩ hb hgraph (localLogDataFamily ξ₀ hd ξ) ⟨y, hy⟩ :=
        congrArg (fun f : C(closure Ω, ℝ) => f ⟨y, hy⟩) hlocal
      _ = lifting hΩ hb hgraph (localLogDataFamily ξ₀ hd ξ) y := rfl
  apply ContinuousMap.ext
  intro x
  rw [regularPartGradientMap_apply hΩ hb hgraph hξΩ]
  change
    fderivWithin ℝ
        (fun y => regularPartJoint hΩ hb hgraph (y, ξ)) (closure Ω) x =
      fderivWithin ℝ
        (lifting hΩ hb hgraph (localLogDataFamily ξ₀ hd ξ)) (closure Ω) x
  exact fderivWithin_congr' he x.property

/-- The actual spatial gradients depend continuously on the pole in the
uniform topology on the whole closure, including the original boundary. -/
theorem regularPartGradientMap_continuousOn [CompactSpace (closure Ω)]
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) :
    ContinuousOn (regularPartGradientMap hΩ hb hgraph) Ω := by
  intro ξ hξ
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hΩ ξ hξ
  have hξ16 : ξ ∈ ball ξ (d / 16) :=
    mem_ball_self (by positivity)
  have hC :=
    ((localLogHarmonicGradient_continuousOn hΩ hb hgraph ξ hd)
      ξ hξ16).continuousAt (isOpen_ball.mem_nhds hξ16)
  have he :
      regularPartGradientMap hΩ hb hgraph =ᶠ[𝓝 ξ]
        (fun q => liftingGradientMap hΩ hb hgraph (localLogDataFamily ξ hd q)) := by
    filter_upwards
      [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < d / 8))]
      with q hq
    exact regularPartGradientMap_local_eq hΩ hb hgraph hd hball hq
  exact (hC.congr_of_eventuallyEq he).continuousWithinAt

end RadialPower.MatchingGreen
