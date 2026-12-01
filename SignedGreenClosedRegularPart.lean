import MatchingGreenJointDefinition
import MatchingGreenSpatialGradientContinuity
import MatchingGreenPoleC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Actual spatial derivative on the whole original closed domain. -/
def regularPartSpatialDerivative {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) (z : Plane × Plane) :
    Plane →L[ℝ] ℝ :=
  fderivWithin ℝ (fun x => regularPartJoint hΩ hΩb hgraph (x,z.2)) (closure Ω) z.1

theorem regularPartSpatialDerivative_local_eq {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {ξ₀ : Plane} {d : ℝ} (hd : 0 < d) (hball : ball ξ₀ d ⊆ Ω)
    {ξ : Plane} (hξ : ξ ∈ ball ξ₀ (d/8)) (x : closure Ω) :
    regularPartSpatialDerivative hΩ hΩb hgraph (x,ξ) =
      liftingGradientMap hΩ hΩb hgraph (localLogDataFamily ξ₀ hd ξ) x := by
  have hξΩ := hball (ball_subset_ball (by linarith : d/8 ≤ d) hξ)
  apply fderivWithin_congr' _ x.property
  intro y hy
  change regularPartJoint hΩ hΩb hgraph (y,ξ) = _
  rw [regularPartJoint_eq_map hΩ hΩb hgraph hξΩ ⟨y,hy⟩,
    regularPartMap_local_eq hΩ hΩb hgraph hd hball hξ]
  rfl

/-- The actual regular part is jointly continuous including the spatial
boundary. No pole is allowed on the boundary. -/
theorem regularPartJoint_continuous_closed_open {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) :
    ContinuousOn (regularPartJoint hΩ hΩb hgraph) (closure Ω ×ˢ Ω) := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩb.isCompact_closure
  let S := closure Ω ×ˢ Ω
  have hx : Continuous (fun z : S => (⟨(z : Plane × Plane).1,z.property.1⟩ : closure Ω)) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hξ : Continuous (fun z : S => (z : Plane × Plane).2) :=
    continuous_snd.comp continuous_subtype_val
  have hmap := (regularPartMap_contDiffOn_one hΩ hΩb hgraph).continuousOn.comp_continuous hξ
    (fun z => z.property.2)
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (hmap.eval hx).congr
  intro z
  exact (regularPartJoint_eq_map hΩ hΩb hgraph z.property.2
    ⟨(z : Plane × Plane).1,z.property.1⟩).symm

/-- Joint continuity of the true spatial derivative up to the spatial
boundary follows from uniform-norm continuity of harmonic extension gradients. -/
theorem regularPartSpatialDerivative_continuous_closed_open {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) :
    ContinuousOn (regularPartSpatialDerivative hΩ hΩb hgraph) (closure Ω ×ˢ Ω) := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩb.isCompact_closure
  let S := closure Ω ×ˢ Ω
  have hx : Continuous (fun z : S => (⟨(z : Plane × Plane).1,z.property.1⟩ : closure Ω)) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hξ : Continuous (fun z : S => (z : Plane × Plane).2) :=
    continuous_snd.comp continuous_subtype_val
  apply continuousOn_iff_continuous_domRestrict.mpr
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hΩ (z : Plane × Plane).2 z.property.2
  have hz16 : (z : Plane × Plane).2 ∈ ball (z : Plane × Plane).2 (d/16) :=
    mem_ball_self (by positivity)
  have hc := ((localLogHarmonicGradient_continuousOn hΩ hΩb hgraph (z : Plane × Plane).2 hd)
    _ hz16).continuousAt (isOpen_ball.mem_nhds hz16)
  have hcomp : ContinuousAt (fun w : S =>
      liftingGradientMap hΩ hΩb hgraph (localLogDataFamily (z : Plane × Plane).2 hd
        (w : Plane × Plane).2)) z :=
    hc.comp (f := fun w : S => (w : Plane × Plane).2) hξ.continuousAt
  have heval := hcomp.eval hx.continuousAt
  apply heval.congr_of_eventuallyEq
  filter_upwards [hξ.continuousAt.eventually (isOpen_ball.mem_nhds hz16)] with w hw
  exact (regularPartSpatialDerivative_local_eq hΩ hΩb hgraph hd hball
    (ball_subset_ball (by linarith : d/16 ≤ d/8) hw)
    ⟨(w : Plane × Plane).1,w.property.1⟩)

end RadialPower.SignedGreen
