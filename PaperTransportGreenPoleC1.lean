import PaperConstructionGreenLift
import PaperConstructionDifferentialNorm
import MatchingGreenLogDerivativeLipschitz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport PlanarPDE.NormalizedBoundary
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Set V} [CompactSpace (closure Ω)]

def localLogHarmonicDerivativeFamily (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (ξ₀ : V) {d : ℝ} (hd : 0 < d) (ξ : V) : V →L[ℝ] C(closure Ω,ℝ) := by
  classical
  exact if hξ : ξ ∈ ball ξ₀ (d/8) then
    liftingDifferential hΩ hΩb hgraph (localLogPoleDifferential ξ₀ hd ξ hξ)
  else 0

/-- True boundary derivative differences and maximum-principle contraction
give continuity in the actual operator norm of the harmonic pole derivative. -/
theorem localLogHarmonicDerivativeFamily_continuousOn
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (ξ₀ : V) {d : ℝ} (hd : 0 < d) :
    ContinuousOn (localLogHarmonicDerivativeFamily hΩ hΩb hgraph ξ₀ hd) (ball ξ₀ (d/16)) := by
  have hboundary : IsCompact (frontier Ω) :=
    hΩb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨C,hC,hb⟩ := localLogLifting_fderiv_pole_lipschitz ξ₀ hd hboundary
  have hsmall {ξ : V} (hξ : ξ ∈ ball ξ₀ (d/16)) : ξ ∈ ball ξ₀ (d/8) :=
    Metric.ball_subset_ball (by linarith) hξ
  have hLip : LipschitzOnWith ⟨C,hC.le⟩
      (localLogHarmonicDerivativeFamily hΩ hΩb hgraph ξ₀ hd) (ball ξ₀ (d/16)) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro ξ hξ η hη
    dsimp only [localLogHarmonicDerivativeFamily]
    rw [dif_pos (hsmall hξ),dif_pos (hsmall hη)]
    apply liftingDifferential_sub_norm hΩ hΩb hgraph _ _
      (mul_nonneg hC.le (norm_nonneg (ξ-η)))
    intro h x hx
    change ‖fderiv ℝ (localLogLifting ξ₀ d hd) (ξ,x) (h,0)-
      fderiv ℝ (localLogLifting ξ₀ d hd) (η,x) (h,0)‖ ≤ C*‖ξ-η‖*‖h‖
    rw [← sub_apply]
    exact ((fderiv ℝ (localLogLifting ξ₀ d hd) (ξ,x)-
      fderiv ℝ (localLogLifting ξ₀ d hd) (η,x)).le_opNorm (h,0)).trans
      (by simpa only [Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg h)] using
        mul_le_mul_of_nonneg_right (hb η hη ξ hξ x hx) (norm_nonneg (h,(0 : V))))
  exact hLip.continuousOn

/-- Genuine C1 in the pole variable for the actual closed-domain harmonic
extension of the logarithmic data. -/
theorem localLogHarmonic_contDiffOn_one
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (ξ₀ : V) {d : ℝ} (hd : 0 < d) :
    ContDiffOn ℝ 1 (fun q => liftingMap hΩ hΩb hgraph (localLogDataFamily ξ₀ hd q))
      (ball ξ₀ (d/16)) := by
  intro ξ hξ
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_one_iff.mpr
  refine ⟨localLogHarmonicDerivativeFamily hΩ hΩb hgraph ξ₀ hd,
    ball ξ₀ (d/16),isOpen_ball.mem_nhds hξ,
    localLogHarmonicDerivativeFamily_continuousOn hΩ hΩb hgraph ξ₀ hd,?_⟩
  intro q hq
  have hq8 : q ∈ ball ξ₀ (d/8) := Metric.ball_subset_ball (by linarith) hq
  simpa only [localLogHarmonicDerivativeFamily,dif_pos hq8] using
    localLogHarmonic_hasFDerivAt hΩ hΩb hgraph ξ₀ hd hq

/-- The original canonical Green regular part is genuinely C1 in its pole,
with values in the uniform-norm space on the whole original closure. -/
theorem regularPartMap_contDiffOn_one
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x) :
    ContDiffOn ℝ 1 (regularPartMap hΩ hΩb hgraph) Ω := by
  intro ξ hξ
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hΩ ξ hξ
  have hξ16 : ξ ∈ ball ξ (d/16) := mem_ball_self (by positivity)
  have hC := ((localLogHarmonic_contDiffOn_one hΩ hΩb hgraph ξ hd) ξ hξ16).contDiffAt
    (isOpen_ball.mem_nhds hξ16)
  have he : regularPartMap hΩ hΩb hgraph =ᶠ[𝓝 ξ]
      (fun q => liftingMap hΩ hΩb hgraph (localLogDataFamily ξ hd q)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < d/8))] with q hq
    exact regularPartMap_local_eq hΩ hΩb hgraph hd hball hq
  exact (hC.congr_of_eventuallyEq he).contDiffWithinAt

end PlanarArxiv.Construction
