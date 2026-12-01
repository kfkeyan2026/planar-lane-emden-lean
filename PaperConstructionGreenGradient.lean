import PaperConstructionLiftingGradientContinuity
import PaperConstructionGreenData
import PaperConstructionGreenLift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower.MatchingGreen
open scoped NNReal

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

namespace PlanarArxiv.Construction

open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {Ω : Set V}

/-- The actual spatial gradient on the full original closure, bundled as a
continuous map. The value at poles outside the domain is zero. -/
def regularPartGradientMap
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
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
          ((greenRegularPart_closed_C2 hΩ hb hgraph hholder hα₀ hα₀1 hξ).continuousOn_fderivWithin
            (finite_C2_uniqueDiffOn_closure hΩ hgraph)
            (by norm_num)).domRestrict⟩
    else 0

theorem regularPartGradientMap_apply
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {ξ : V} (hξ : ξ ∈ Ω) (x : closure Ω) :
    regularPartGradientMap hΩ hb hgraph hholder hα₀ hα₀1 ξ x =
      fderivWithin ℝ
        (fun y => regularPartJoint hΩ hb hgraph (y, ξ)) (closure Ω) x := by
  simp [regularPartGradientMap, hξ]

/-- Equality of the canonical and lifting gradients follows from equality
of their values on the full closure. -/
theorem regularPartGradientMap_local_eq
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {ξ₀ : V} {d : ℝ} (hd : 0 < d) (hball : ball ξ₀ d ⊆ Ω)
    {ξ : V} (hξ : ξ ∈ ball ξ₀ (d / 8)) :
    regularPartGradientMap hΩ hb hgraph hholder hα₀ hα₀1 ξ =
      liftingGradientMap hΩ hb hgraph hholder hα₀ hα₀1 (localLogDataFamily ξ₀ hd ξ) := by
  have hξΩ : ξ ∈ Ω :=
    hball (Metric.ball_subset_ball (by linarith) hξ)
  have hlocal :=
    regularPartMap_local_eq hΩ hb hgraph hd hball hξ
  have he :
      EqOn (fun y => regularPartJoint hΩ hb hgraph (y, ξ))
        (harmonicLift hΩ hb hgraph (localLogDataFamily ξ₀ hd ξ))
        (closure Ω) := by
    intro y hy
    calc
      regularPartJoint hΩ hb hgraph (y, ξ) =
          regularPartMap hΩ hb hgraph ξ ⟨y, hy⟩ :=
        regularPartJoint_eq_map hΩ hb hgraph hξΩ ⟨y, hy⟩
      _ = liftingMap hΩ hb hgraph (localLogDataFamily ξ₀ hd ξ) ⟨y, hy⟩ :=
        congrArg (fun f : C(closure Ω, ℝ) => f ⟨y, hy⟩) hlocal
      _ = harmonicLift hΩ hb hgraph (localLogDataFamily ξ₀ hd ξ) y := rfl
  apply ContinuousMap.ext
  intro x
  rw [regularPartGradientMap_apply hΩ hb hgraph hholder hα₀ hα₀1 hξΩ]
  change
    fderivWithin ℝ
        (fun y => regularPartJoint hΩ hb hgraph (y, ξ)) (closure Ω) x =
      fderivWithin ℝ
        (harmonicLift hΩ hb hgraph (localLogDataFamily ξ₀ hd ξ)) (closure Ω) x
  exact fderivWithin_congr' he x.property

/-- The actual spatial gradients depend continuously on the pole in the
uniform topology on the whole closure, including the original boundary. -/
theorem regularPartGradientMap_continuousOn [CompactSpace (closure Ω)]
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) :
    ContinuousOn (regularPartGradientMap hΩ hb hgraph hholder hα₀ hα₀1) Ω := by
  intro ξ hξ
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hΩ ξ hξ
  have hξ16 : ξ ∈ ball ξ (d / 16) :=
    mem_ball_self (by positivity)
  have hC :=
    ((localLogHarmonicGradient_continuousOn hΩ hb hgraph hholder hα₀ hα₀1 ξ hd)
      ξ hξ16).continuousAt (isOpen_ball.mem_nhds hξ16)
  have he :
      regularPartGradientMap hΩ hb hgraph hholder hα₀ hα₀1 =ᶠ[𝓝 ξ]
        (fun q => liftingGradientMap hΩ hb hgraph hholder hα₀ hα₀1 (localLogDataFamily ξ hd q)) := by
    filter_upwards
      [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < d / 8))]
      with q hq
    exact regularPartGradientMap_local_eq hΩ hb hgraph hholder hα₀ hα₀1 hd hball hq
  exact (hC.congr_of_eventuallyEq he).continuousWithinAt

end PlanarArxiv.Construction
