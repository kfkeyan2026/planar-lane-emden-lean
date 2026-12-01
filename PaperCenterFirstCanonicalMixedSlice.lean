import CenterFirstCanonicalMixedSlice
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperCenterFirstCanonicalGradientC2
import PaperCenterFirstLiftingParameterGradient
import PaperReducedRegularGradientJointC1Integrated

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
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Set E} [CompactSpace (closure Ω)]
attribute [local instance] gradientNormedAddCommGroup gradientNorm gradientNormedSpace

omit [CompactSpace (closure Ω)] in
theorem canonical_gradient_smooth_lifting_germ
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {q : E} (hq : q ∈ Ω) :
    ∃ (F : E × E → ℝ) (hF : ContDiff ℝ 6 F),
      regularPartGradientMap hΩ hb hgraph hholder hα₀ hα₀1 =ᶠ[𝓝 q]
        (fun a => liftingGradientMap hΩ hb hgraph hholder hα₀ hα₀1
          (smoothLiftingData F (hF.of_le (by norm_num)) a)) := by
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hΩ q hq
  let η : ContDiffBump q := ⟨d/32,d/16,by positivity,by linarith⟩
  let F : E×E→ℝ := fun z=>η z.1*localLogLifting q d hd z
  have hF : ContDiff ℝ 6 F := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z.1∈tsupport η
    · have hz16 : z.1∈closedBall q (d/16) := by simpa only [η.tsupport_eq] using hz
      have hz8 : z.1∈ball q (d/8) := by
        have hdist := mem_closedBall.mp hz16
        apply mem_ball.mpr
        linarith
      exact ((η.contDiff : ContDiff ℝ 6 (η:E→ℝ)).contDiffAt.comp z contDiffAt_fst).mul
        (localLogLifting_contDiffAt q hd hz8 6)
    · have he := (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto
        (continuousAt_fst : ContinuousAt (Prod.fst:E×E→E) z).tendsto
      apply (contDiffAt_const : ContDiffAt ℝ 6 (fun _:E×E=>(0:ℝ)) z).congr_of_eventuallyEq
      filter_upwards [he] with w hw
      change η w.1*localLogLifting q d hd w=0
      change η w.1=0 at hw
      rw [hw,zero_mul]
  have he : regularPartGradientMap hΩ hb hgraph hholder hα₀ hα₀1 =ᶠ[𝓝 q]
      (fun a=>liftingGradientMap hΩ hb hgraph hholder hα₀ hα₀1 (smoothLiftingData F (hF.of_le (by norm_num)) a)) := by
    filter_upwards [ball_mem_nhds q (by positivity : 0<d/32)] with a ha
    have haΩ : a∈Ω := hball ((ball_subset_ball (by linarith)) ha)
    have hηa : η a=1 := η.one_of_mem_closedBall (ball_subset_closedBall ha)
    have htrace : EqOn (smoothLiftingData F (hF.of_le (by norm_num)) a:E→ℝ)
        (fun x=>Real.log (1/‖x-a‖)/(2*Real.pi)) (frontier Ω) := by
      intro x hx
      change η a*localLogLifting q d hd (a,x)=_
      rw [hηa,one_mul]
      exact localLogLifting_boundary hΩ hd hball a hx
    have hsame := lifting_eq_greenRegularPart hΩ hb hgraph (smoothLiftingData F (hF.of_le (by norm_num)) a) haΩ htrace
    apply ContinuousMap.ext
    intro x
    rw [regularPartGradientMap_apply_green hΩ hb hgraph hholder hα₀ hα₀1 haΩ]
    exact (fderivWithin_congr' hsame x.property).symm
  exact ⟨F, hF, he⟩

/-- The actual mixed first derivative, with pole fixed, is spatially C1.
This comes from its harmonic boundary derivative, not an assumed mixed jet. -/
theorem canonical_fixed_pole_gradient_derivative_contDiffOn
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {q : E} (hq : q ∈ Ω) :
    ContDiffOn ℝ 1 (fun x => fderiv ℝ
      (fun a => fderiv ℝ (fun y => regularPartJoint hΩ hb hg (y,a)) x) q) Ω := by
  obtain ⟨F, hF, he⟩ := canonical_gradient_smooth_lifting_germ hΩ hb hg hholder hα₀ hα₀1 hq
  have hc := smooth_lifting_fixed_parameter_gradient_contDiffOn hΩ hb hg hholder hα₀ hα₀1 F
    (hF.of_le (by norm_num)) q
  apply hc.congr
  intro x hx
  have hfun : (fun a => fderiv ℝ (fun y => regularPartJoint hΩ hb hg (y,a)) x) =ᶠ[𝓝 q]
      (fun a => fderiv ℝ (harmonicLift hΩ hb hg (smoothLiftingData F (hF.of_le (by norm_num)) a)) x) := by
    filter_upwards [he, hΩ.mem_nhds hq] with a ha haΩ
    rw [← regularPartGradientMap_eq_spatial_fderiv hΩ hb hg hholder hα₀ hα₀1 haΩ hx, ha]
    exact fderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hx) subset_closure)
  exact hfun.fderiv_eq

omit [CompactSpace (closure Ω)] in
/-- The base spatial gradient has its genuine second spatial derivative by
planar harmonic analyticity. -/
theorem canonical_fixed_pole_gradient_contDiffOn_two
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x) {q : E} (hq : q ∈ Ω) :
    ContDiffOn ℝ 2 (fun x => fderiv ℝ (fun y => regularPartJoint hΩ hb hg (y,q)) x) Ω := by
  have he : (fun y => regularPartJoint hΩ hb hg (y,q)) = greenRegularPart hΩ hb hg q hq :=
    funext (regularPartJoint_eq_greenRegularPart hΩ hb hg hq)
  rw [he]
  have hc := SharpSchauder.plane_harmonic_contDiffOn hΩ (greenRegularPart_spec hΩ hb hg q hq).2.1 3
  intro x hx
  exact (((hc x hx).contDiffAt (hΩ.mem_nhds hx)).fderiv_right
    (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)).contDiffWithinAt

end PlanarArxiv.Construction
