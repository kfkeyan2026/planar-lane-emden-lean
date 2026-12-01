import CenterFirstLiftingParameterGradient
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperCenterFirstSmoothLiftingC2
import SharpPlaneHarmonicSmooth

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.MatchingGreen
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectionBoundaryRegularity.ClassicalBridge Transport ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable {Ω : Set E} [CompactSpace (closure Ω)]
attribute [local instance] gradientNormedAddCommGroup gradientNorm gradientNormedSpace

theorem smooth_lifting_gradient_hasFDerivAt
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    (F : P × E → ℝ) (hF : ContDiff ℝ 5 F) (a : P) :
    HasFDerivAt (fun b => liftingGradientMap hΩ hb hg hholder hα₀ hα₀1 (smoothLiftingData F hF b))
      (liftingGradientDifferential hΩ hb hg hholder hα₀ hα₀1 (smoothLiftingDataDifferential F hF a)) a := by
  apply hasFDerivAt_liftingGradient_of_two_jet_taylor hΩ hb hg hholder hα₀ hα₀1
    (smoothLiftingData F hF) (smoothLiftingDataDifferential F hF a) a
  intro ε hε
  have hto : Tendsto (fun h : P => a + h) (𝓝 0) (𝓝 a) := by
    have hc : Continuous (fun h : P => a + h) := continuous_const.add continuous_id
    simpa only [add_zero] using hc.tendsto (0 : P)
  have hh := hto.eventually (compact_two_jet_parameter_taylor hb.isCompact_closure F
    (hF.of_le (by norm_num)) a ε hε)
  filter_upwards [hh] with h hh
  intro x hx j hj
  change ‖iteratedFDeriv ℝ j
    (fun y => F (a + h, y) - F (a, y) - fderiv ℝ (fun q => F (q, y)) a h) x‖ ≤ ε * ‖h‖
  simpa only [add_sub_cancel_left] using hh x hx j hj

theorem smooth_lifting_gradient_parameter_apply
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    (F : P × E → ℝ) (hF : ContDiff ℝ 5 F) (a v : P) {x : E} (hx : x ∈ Ω) :
    (fderiv ℝ (fun q => fderiv ℝ (harmonicLift hΩ hb hg (smoothLiftingData F hF q)) x) a) v =
      fderiv ℝ (harmonicLift hΩ hb hg (smoothLiftingDataDifferential F hF a v)) x := by
  have hd := (ContinuousMap.evalCLM ℝ (⟨x, subset_closure hx⟩ : closure Ω)).hasFDerivAt.comp a
    (smooth_lifting_gradient_hasFDerivAt hΩ hb hg hholder hα₀ hα₀1 F hF a)
  have he : (fun q => liftingGradientMap hΩ hb hg hholder hα₀ hα₀1 (smoothLiftingData F hF q)
      ⟨x, subset_closure hx⟩) =
      (fun q => fderiv ℝ (harmonicLift hΩ hb hg (smoothLiftingData F hF q)) x) := by
    funext q
    exact fderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hx) subset_closure)
  change HasFDerivAt
    (fun q => liftingGradientMap hΩ hb hg hholder hα₀ hα₀1 (smoothLiftingData F hF q) ⟨x, subset_closure hx⟩)
    ((ContinuousMap.evalCLM ℝ (⟨x, subset_closure hx⟩ : closure Ω)).comp
      (liftingGradientDifferential hΩ hb hg hholder hα₀ hα₀1 (smoothLiftingDataDifferential F hF a))) a at hd
  rw [he] at hd
  rw [hd.fderiv]
  change fderivWithin ℝ
    (harmonicLift hΩ hb hg (smoothLiftingDataDifferential F hF a v)) (closure Ω) x = _
  exact fderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hx) subset_closure)

/-- The actual pole derivative of the spatial gradient is itself a smooth
spatial gradient of the derivative boundary lifting. No mixed regularity
or target derivative is supplied. -/
theorem smooth_lifting_fixed_parameter_gradient_contDiffOn
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    (F : P × E → ℝ) (hF : ContDiff ℝ 5 F) (a : P) :
    ContDiffOn ℝ 1
      (fun x => fderiv ℝ (fun q => fderiv ℝ (harmonicLift hΩ hb hg (smoothLiftingData F hF q)) x) a) Ω := by
  apply contDiffOn_clm_apply.mpr
  intro v
  have hc : ContDiffOn ℝ 1
      (fun x => fderiv ℝ (harmonicLift hΩ hb hg (smoothLiftingDataDifferential F hF a v)) x) Ω := by
    intro x hx
    exact (((lifting_closed_spec hΩ hb hg hholder hα₀ hα₀1
      (smoothLiftingDataDifferential F hF a v)).2.1 x hx).1.fderiv_right
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).contDiffWithinAt
  apply hc.congr
  intro x hx
  exact smooth_lifting_gradient_parameter_apply hΩ hb hg hholder hα₀ hα₀1 F hF a v hx

end PlanarArxiv.Construction
