import PaperTransportGreenPoleC1
import PaperConstructionGreenData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport PlanarPDE.NormalizedBoundary
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The true pole derivative of the canonical regular part is represented by
an actual classical harmonic function, obtained by differentiating its concrete
logarithmic boundary lifting. No mixed Green derivative is assumed. -/
theorem regularPartMap_derivative_harmonic_representative
    {Ω : Set E} [CompactSpace (closure Ω)]
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {q : E} (hq : q ∈ Ω) (v : E) :
    ∃ H : E → ℝ, ContinuousOn H (closure Ω) ∧ HarmonicOnNhd H Ω ∧
      ∀ x : closure Ω, H x=(fderiv ℝ (regularPartMap hΩ hb hgraph) q v) x := by
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hΩ q hq
  have hq8 : q ∈ ball q (d/8) := mem_ball_self (by positivity)
  have hq16 : q ∈ ball q (d/16) := mem_ball_self (by positivity)
  let D := localLogPoleDifferential q hd q hq8
  let H := harmonicLift hΩ hb hgraph (D v)
  have he : regularPartMap hΩ hb hgraph =ᶠ[𝓝 q]
      (fun z => liftingMap hΩ hb hgraph (localLogDataFamily q hd z)) := by
    filter_upwards [isOpen_ball.mem_nhds hq8] with z hz
    exact regularPartMap_local_eq hΩ hb hgraph hd hball hz
  have hder := (localLogHarmonic_hasFDerivAt hΩ hb hgraph q hd hq16).congr_of_eventuallyEq he
  have hDv : Continuous (D v : E → ℝ) :=
    (show ContDiff ℝ 4 (D v : E → ℝ) from (D v).property).continuous
  have hH := harmonicLift_spec hΩ hb hgraph hDv.continuousOn
  refine ⟨H,hH.1,hH.2.1,?_⟩
  intro x
  rw [hder.fderiv]
  rfl

/-- Compact pole sets control both the actual regular part and its actual
pole derivative in the uniform norm on the entire original closure. -/
theorem regularPartMap_compact_value_derivative_bound
    {Ω : Set E} [CompactSpace (closure Ω)]
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ K,
      ‖regularPartMap hΩ hb hgraph q‖ ≤ C ∧
      ‖fderiv ℝ (regularPartMap hΩ hb hgraph) q‖ ≤ C := by
  have hc : ∀ q ∈ K, ContDiffAt ℝ 1 (regularPartMap hΩ hb hgraph) q :=
    fun q hq => ((regularPartMap_contDiffOn_one hΩ hb hgraph) q (hKΩ hq)).contDiffAt
      (hΩ.mem_nhds (hKΩ hq))
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn
    (fun q hq => (hc q hq).continuousAt.continuousWithinAt)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (fun q hq => ((hc q hq).continuousAt_fderiv (by norm_num)).continuousWithinAt)
  refine ⟨1+|A|+|B|,by positivity,?_⟩
  intro q hq
  constructor
  · exact (hA q hq).trans (by linarith [le_abs_self A,abs_nonneg B])
  · exact (hB q hq).trans (by linarith [le_abs_self B,abs_nonneg A])

end PlanarArxiv.Construction
