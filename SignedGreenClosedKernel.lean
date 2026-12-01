import SignedGreenClosedRegularPart

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def logarithmicFundamental (x : Plane) : ℝ := -Real.log ‖x‖/(2*Real.pi)

theorem logarithmicFundamental_contDiffAt {x : Plane} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 logarithmicFundamental x :=
  ((contDiffAt_norm ℝ hx).log (norm_ne_zero_iff.mpr hx)).neg.div_const _

def canonicalSpatialDerivative {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) (z : Plane × Plane) :
    Plane →L[ℝ] ℝ :=
  fderivWithin ℝ (fun x => canonicalGreen hΩ hΩb hgraph (x,z.2)) (closure Ω) z.1

theorem canonicalSpatialDerivative_eq {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {x ξ : Plane} (hx : x ∈ closure Ω) (hξ : ξ ∈ Ω) (hne : x ≠ ξ) :
    canonicalSpatialDerivative hΩ hΩb hgraph (x,ξ) =
      fderiv ℝ logarithmicFundamental (x-ξ) -
        regularPartSpatialDerivative hΩ hΩb hgraph (x,ξ) := by
  have hu := finite_C4_uniqueDiffOn_closure hΩ hΩb hgraph x hx
  have hlog : DifferentiableAt ℝ (fun y => logarithmicFundamental (y-ξ)) x :=
    differentiableAt_comp_sub ξ |>.mpr
      ((logarithmicFundamental_contDiffAt (sub_ne_zero.mpr hne)).differentiableAt (by norm_num))
  have hR : DifferentiableWithinAt ℝ (fun y => regularPartJoint hΩ hΩb hgraph (y,ξ))
      (closure Ω) x := by
    have he : (fun y => regularPartJoint hΩ hΩb hgraph (y,ξ)) =
        greenRegularPart hΩ hΩb hgraph ξ hξ :=
      funext (regularPartJoint_eq_greenRegularPart hΩ hΩb hgraph hξ)
    rw [he]
    exact (greenRegularPart_spec hΩ hΩb hgraph ξ hξ).1.differentiableOn (by norm_num) x hx
  change fderivWithin ℝ (fun y => logarithmicFundamental (y-ξ)-
    regularPartJoint hΩ hΩb hgraph (y,ξ)) (closure Ω) x = _
  rw [fderivWithin_fun_sub hu hlog.differentiableWithinAt hR,
    fderivWithin_eq_fderiv hu hlog, fderiv_comp_sub]
  rfl

theorem canonicalGreen_continuous_closed_off_diagonal {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) :
    ContinuousOn (canonicalGreen hΩ hΩb hgraph)
      {z : Plane × Plane | z.1 ∈ closure Ω ∧ z.2 ∈ Ω ∧ z.1 ≠ z.2} := by
  intro z hz
  have hlog := (logarithmicFundamental_contDiffAt (sub_ne_zero.mpr hz.2.2)).continuousAt
  have hc := hlog.comp (f := fun w : Plane × Plane => w.1-w.2)
    (continuous_fst.sub continuous_snd).continuousAt
  exact hc.continuousWithinAt.sub
    ((regularPartJoint_continuous_closed_open hΩ hΩb hgraph).mono
      (fun _ h => ⟨h.1,h.2.1⟩) z hz)

/-- The genuine derivative within the original closure varies jointly
continuously away from the pole, including all spatial boundary points. -/
theorem canonicalSpatialDerivative_continuous_closed_off_diagonal {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) :
    ContinuousOn (canonicalSpatialDerivative hΩ hΩb hgraph)
      {z : Plane × Plane | z.1 ∈ closure Ω ∧ z.2 ∈ Ω ∧ z.1 ≠ z.2} := by
  have hlog : ContinuousOn (fun z : Plane × Plane => fderiv ℝ logarithmicFundamental (z.1-z.2))
      {z : Plane × Plane | z.1 ∈ closure Ω ∧ z.2 ∈ Ω ∧ z.1 ≠ z.2} := by
    intro z hz
    have hc := ((logarithmicFundamental_contDiffAt (sub_ne_zero.mpr hz.2.2)).fderiv_right
      (m := 0) (by norm_num)).continuousAt
    exact (hc.comp (f := fun w : Plane × Plane => w.1-w.2)
      (continuous_fst.sub continuous_snd).continuousAt).continuousWithinAt
  have hR := (regularPartSpatialDerivative_continuous_closed_open hΩ hΩb hgraph).mono
    (show {z : Plane × Plane | z.1 ∈ closure Ω ∧ z.2 ∈ Ω ∧ z.1 ≠ z.2} ⊆ closure Ω ×ˢ Ω from
      fun _ h => ⟨h.1,h.2.1⟩)
  apply (hlog.sub hR).congr
  intro z hz
  exact canonicalSpatialDerivative_eq hΩ hΩb hgraph hz.1 hz.2.1 hz.2.2

end RadialPower.SignedGreen
