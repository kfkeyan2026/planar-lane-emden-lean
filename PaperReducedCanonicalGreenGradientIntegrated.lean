import PaperConstructionGreenGradient
import PaperReducedSmoothLiftingGradientC1
import PaperConstructionGreenData
import MatchingGreenCanonicalDerivative
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.MatchingGreen RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The shared Construction gradient map has the Green representative used
by the later C1 proof. This is a genuine function identity, not a definitional
identification of the two previously separate implementations. -/
theorem regularPartGradientMap_apply_green {Ω:Set E} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {q:E} (hq:q∈Ω) (x:closure Ω) :
    regularPartGradientMap hΩ hb hgraph hholder hα₀ hα₀1 q x =
      fderivWithin ℝ (greenRegularPart hΩ hb hgraph q hq) (closure Ω) x := by
  rw [regularPartGradientMap_apply hΩ hb hgraph hholder hα₀ hα₀1 hq]
  have he : (fun y=>regularPartJoint hΩ hb hgraph (y,q)) =
      greenRegularPart hΩ hb hgraph q hq :=
    funext (regularPartJoint_eq_greenRegularPart hΩ hb hgraph hq)
  rw [he]

theorem regularPartGradientMap_eq_spatial_fderiv {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {q x:E} (hq:q∈Ω) (hx:x∈Ω) :
    regularPartGradientMap hΩ hb hgraph hholder hα₀ hα₀1 q ⟨x,subset_closure hx⟩ =
      fderiv ℝ (fun y=>regularPartJoint hΩ hb hgraph (y,q)) x := by
  rw [regularPartGradientMap_apply_green hΩ hb hgraph hholder hα₀ hα₀1 hq,
    fderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hx) subset_closure)]
  have he : (fun y=>regularPartJoint hΩ hb hgraph (y,q)) =
      greenRegularPart hΩ hb hgraph q hq :=
    funext (regularPartJoint_eq_greenRegularPart hΩ hb hgraph hq)
  rw [he]

/-- The actual canonical regular part is C1 in its pole with values in the
uniform norm of its entire closed spatial-gradient field. The proof uses
the concrete smooth logarithmic boundary harmonicLift and the genuine weak
Dirichlet estimate, not a mixed Green regularity premise. -/
theorem regularPartGradientMap_contDiffOn_one {Ω:Set E} [CompactSpace (closure Ω)]
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) :
    ContDiffOn ℝ 1 (regularPartGradientMap hΩ hb hgraph hholder hα₀ hα₀1) Ω := by
  intro q hq
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hΩ q hq
  let η : ContDiffBump q := ⟨d/32,d/16,by positivity,by linarith⟩
  let F : E×E→ℝ := fun z=>η z.1*localLogLifting q d hd z
  have hF : ContDiff ℝ 5 F := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z.1∈tsupport η
    · have hz16 : z.1∈closedBall q (d/16) := by simpa only [η.tsupport_eq] using hz
      have hz8 : z.1∈ball q (d/8) := by
        have hdist := mem_closedBall.mp hz16
        apply mem_ball.mpr
        linarith
      exact ((η.contDiff : ContDiff ℝ 5 (η:E→ℝ)).contDiffAt.comp z contDiffAt_fst).mul
        (localLogLifting_contDiffAt q hd hz8 5)
    · have he := (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto
        (continuousAt_fst : ContinuousAt (Prod.fst:E×E→E) z).tendsto
      apply (contDiffAt_const : ContDiffAt ℝ 5 (fun _:E×E=>(0:ℝ)) z).congr_of_eventuallyEq
      filter_upwards [he] with w hw
      change η w.1*localLogLifting q d hd w=0
      change η w.1=0 at hw
      rw [hw,zero_mul]
  have hC := (smooth_lifting_gradient_contDiff hΩ hb hgraph hholder hα₀ hα₀1 F hF).contDiffAt (x:=q)
  have he : regularPartGradientMap hΩ hb hgraph hholder hα₀ hα₀1 =ᶠ[𝓝 q]
      (fun a=>liftingGradientMap hΩ hb hgraph hholder hα₀ hα₀1 (smoothLiftingData F hF a)) := by
    filter_upwards [ball_mem_nhds q (by positivity : 0<d/32)] with a ha
    have haΩ : a∈Ω := hball ((ball_subset_ball (by linarith)) ha)
    have hηa : η a=1 := η.one_of_mem_closedBall (ball_subset_closedBall ha)
    have htrace : EqOn (smoothLiftingData F hF a:E→ℝ)
        (fun x=>Real.log (1/‖x-a‖)/(2*Real.pi)) (frontier Ω) := by
      intro x hx
      change η a*localLogLifting q d hd (a,x)=_
      rw [hηa,one_mul]
      exact localLogLifting_boundary hΩ hd hball a hx
    have hsame := lifting_eq_greenRegularPart hΩ hb hgraph (smoothLiftingData F hF a) haΩ htrace
    apply ContinuousMap.ext
    intro x
    rw [regularPartGradientMap_apply_green hΩ hb hgraph hholder hα₀ hα₀1 haΩ]
    exact (fderivWithin_congr' hsame x.property).symm
  exact (hC.congr_of_eventuallyEq he).contDiffWithinAt

end PlanarArxiv.Construction
