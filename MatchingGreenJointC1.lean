import MatchingGreenLocalPartials
import MatchingGreenJointDefinition
import MatchingJointFromPartials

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

theorem localLogHarmonic_joint_contDiffOn_one [CompactSpace (closure Ω)]
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    (ξ₀ : V) {d : ℝ} (hd : 0 < d) :
    ContDiffOn ℝ 1 (fun z : V × V =>
      lifting hΩ hΩb hgraph (localLogDataFamily ξ₀ hd z.2) z.1)
      (Ω ×ˢ ball ξ₀ (d/16)) := by
  apply (joint_C1_of_continuous_partials hΩ isOpen_ball
    (a := fun z => fderiv ℝ (lifting hΩ hΩb hgraph (localLogDataFamily ξ₀ hd z.2)) z.1)
    (b := fun z => fderiv ℝ (fun q => lifting hΩ hΩb hgraph (localLogDataFamily ξ₀ hd q) z.1) z.2)
    ?_ ?_
    (localLogHarmonic_spatial_derivative_continuousOn hΩ hΩb hgraph ξ₀ hd)
    (localLogHarmonic_pole_derivative_continuousOn hΩ hΩb hgraph ξ₀ hd)).1
  · intro z hz
    exact (localLogHarmonic_spatial_differentiableAt hΩ hΩb hgraph ξ₀ hd z.2 hz.1).hasFDerivAt
  · intro z hz
    exact (localLogHarmonic_pole_hasFDerivAt hΩ hΩb hgraph ξ₀ hd hz.2
      ⟨z.1,subset_closure hz.1⟩).differentiableAt.hasFDerivAt

/-- Actual joint C1 of the canonical Green regular part on the original
domain, including the diagonal. Both partial derivatives were proved from
the genuine harmonic extension and the concrete logarithmic datum. -/
theorem regularPartJoint_contDiffOn_one
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) :
    ContDiffOn ℝ 1 (regularPartJoint hΩ hΩb hgraph) (Ω ×ˢ Ω) := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩb.isCompact_closure
  intro z hz
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hΩ z.2 hz.2
  have hz16 : z ∈ Ω ×ˢ ball z.2 (d/16) := ⟨hz.1,mem_ball_self (by positivity)⟩
  have hc := ((localLogHarmonic_joint_contDiffOn_one hΩ hΩb hgraph z.2 hd) z hz16).contDiffAt
    ((hΩ.prod isOpen_ball).mem_nhds hz16)
  have he : regularPartJoint hΩ hΩb hgraph =ᶠ[𝓝 z]
      (fun y : V × V => lifting hΩ hΩb hgraph (localLogDataFamily z.2 hd y.2) y.1) := by
    filter_upwards [(hΩ.prod isOpen_ball).mem_nhds hz16] with y hy
    have hy8 : y.2 ∈ ball z.2 (d/8) := Metric.ball_subset_ball (by linarith) hy.2
    have hyΩ : y.2 ∈ Ω := hball (Metric.ball_subset_ball (by linarith) hy.2)
    rw [regularPartJoint_eq_map hΩ hΩb hgraph hyΩ ⟨y.1,subset_closure hy.1⟩,
      regularPartMap_local_eq hΩ hΩb hgraph hd hball hy8]
    rfl
  exact (hc.congr_of_eventuallyEq he).contDiffWithinAt

theorem canonicalRobin_contDiffOn_one
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) :
    ContDiffOn ℝ 1 (canonicalRobin hΩ hΩb hgraph) Ω := by
  intro ξ hξ
  have hc := ((regularPartJoint_contDiffOn_one hΩ hΩb hgraph) (ξ,ξ) ⟨hξ,hξ⟩).contDiffAt
    ((hΩ.prod hΩ).mem_nhds ⟨hξ,hξ⟩)
  exact (hc.comp ξ (f := fun η : V => (η,η)) (contDiffAt_id.prodMk contDiffAt_id)).contDiffWithinAt

/-- Actual joint C1 of the canonical Dirichlet Green function off its
diagonal. The singular logarithm is separated from the regular part. -/
theorem canonicalGreen_contDiffOn_one
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) :
    ContDiffOn ℝ 1 (canonicalGreen hΩ hΩb hgraph)
      {z : V × V | z.1 ∈ Ω ∧ z.2 ∈ Ω ∧ z.1 ≠ z.2} := by
  intro z hz
  have hR := ((regularPartJoint_contDiffOn_one hΩ hΩb hgraph) z ⟨hz.1,hz.2.1⟩).contDiffAt
    ((hΩ.prod hΩ).mem_nhds ⟨hz.1,hz.2.1⟩)
  have hn : ContDiffAt ℝ 1 (fun y : V × V => ‖y.1-y.2‖) z :=
    (contDiffAt_norm ℝ (sub_ne_zero.mpr hz.2.2)).comp z (contDiffAt_fst.sub contDiffAt_snd)
  exact (((hn.log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.2.2))).neg.div_const _).sub hR).contDiffWithinAt

end RadialPower.MatchingGreen


