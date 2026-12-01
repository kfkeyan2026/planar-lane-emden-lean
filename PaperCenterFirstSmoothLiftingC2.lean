import CenterFirstSmoothLiftingC2
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedSmoothLiftingGradientC1
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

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

/-- A second genuine parameter derivative of the whole closed harmonic
gradient follows by differentiating its actual smooth boundary lifting. -/
theorem smooth_lifting_gradient_contDiff_two
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    (F : P × E → ℝ) (hF : ContDiff ℝ 6 F) :
    ContDiff ℝ 2 (fun a => liftingGradientMap hΩ hb hgraph hholder hα₀ hα₀1
      (smoothLiftingData F (hF.of_le (by norm_num)) a)) := by
  let hF5 : ContDiff ℝ 5 F := hF.of_le (by norm_num)
  let f := smoothLiftingData F hF5
  let D := smoothLiftingDataDifferential F hF5
  let T := fun a => liftingGradientDifferential hΩ hb hgraph hholder hα₀ hα₀1 (D a)
  have hF3 : ContDiff ℝ 3 F := hF.of_le (by norm_num)
  have hd (a : P) : HasFDerivAt
      (fun b => liftingGradientMap hΩ hb hgraph hholder hα₀ hα₀1 (f b)) (T a) a := by
    apply hasFDerivAt_liftingGradient_of_two_jet_taylor hΩ hb hgraph hholder hα₀ hα₀1 f (D a) a
    intro ε hε
    have hto : Tendsto (fun h : P => a + h) (𝓝 0) (𝓝 a) := by
      have hc : Continuous (fun h : P => a + h) := continuous_const.add continuous_id
      simpa only [add_zero] using hc.tendsto (0 : P)
    have hh := hto.eventually (compact_two_jet_parameter_taylor hb.isCompact_closure F hF3 a ε hε)
    filter_upwards [hh] with h hh
    intro x hx j hj
    change ‖iteratedFDeriv ℝ j
      (fun y => F (a + h, y) - F (a, y) - fderiv ℝ (fun q => F (q, y)) a h) x‖ ≤ ε * ‖h‖
    simpa only [add_sub_cancel_left] using hh x hx j hj
  have hTc : ContDiff ℝ 1 T := by
    apply contDiff_clm_apply_iff.mpr
    intro v
    let G : P × E → ℝ := fun z => fderiv ℝ F z (v, 0)
    have hG : ContDiff ℝ 5 G :=
      (hF.fderiv_right (by norm_num : (5 : ℕ∞ω) + 1 ≤ 6)).clm_apply contDiff_const
    have he : (fun a => T a v) =
        (fun a => liftingGradientMap hΩ hb hgraph hholder hα₀ hα₀1 (smoothLiftingData G hG a)) := by
      funext a
      change liftingGradientMap hΩ hb hgraph hholder hα₀ hα₀1 (D a v) = _
      congr 1
      apply Subtype.ext
      funext x
      change fderiv ℝ (fun q => F (q, x)) a v = fderiv ℝ F (a, x) (v, 0)
      exact congrArg (fun A : P →L[ℝ] ℝ => A v)
        (((hF.differentiable (by norm_num) (a, x)).hasFDerivAt.comp a
          ((hasFDerivAt_id a).prodMk (hasFDerivAt_const x a))).fderiv)
    rw [he]
    exact smooth_lifting_gradient_contDiff hΩ hb hgraph hholder hα₀ hα₀1 G hG
  change ContDiff ℝ 2 (fun a => liftingGradientMap hΩ hb hgraph hholder hα₀ hα₀1 (f a))
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun a => (hd a).differentiableAt, by norm_num, ?_⟩
  have he : fderiv ℝ (fun a => liftingGradientMap hΩ hb hgraph hholder hα₀ hα₀1 (f a)) = T := by
    funext a
    exact (hd a).fderiv
  rw [he]
  exact hTc

end PlanarArxiv.Construction
