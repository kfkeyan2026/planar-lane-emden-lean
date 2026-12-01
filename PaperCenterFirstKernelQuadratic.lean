import CenterFirstKernelQuadratic
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperCenterFirstCanonicalQuadratic
import CenterFirstQuadraticAlgebra
import PaperRefinedInteractionKernels

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem quadraticTaylorAt_of_C2 {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f:X→Y} {a:X} (hf:ContDiffAt ℝ 2 f a) : QuadraticTaylorAt f a := by
  obtain ⟨r,C,hr,hC,hbound⟩:=contDiffAt_two_local_quadratic hf
  exact QuadraticTaylorAt.of_ball hr hC.le hbound

/-- The true Robin gradient has quadratic Taylor remainder, obtained from
the actual regular part on the diagonal and the fixed Riesz map. -/
theorem canonicalRobin_gradient_quadratic {Ω:Set E} [CompactSpace (closure Ω)]
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) {x:E} (hx:x∈Ω) :
    QuadraticTaylorAt (DeGiorgi.smoothGradField (canonicalRobin hΩ hb hg)) x := by
  let K:E×E→E→L[ℝ]ℝ:=fun z=>fderiv ℝ (fun y=>regularPartJoint hΩ hb hg (y,z.1)) z.2
  obtain ⟨r,C,hr,hC,hbound⟩:=regularPart_gradient_joint_quadratic hΩ hb hg hholder hα₀ hα₀1 hx hx
  have hKq:QuadraticTaylorAt K (x,x):=QuadraticTaylorAt.of_ball hr hC.le hbound
  have hKd:DifferentiableAt ℝ K (x,x):=
    ((regularPart_spatial_gradient_joint_contDiffOn_one hΩ hb hg hholder hα₀ hα₀1).contDiffAt
      ((hΩ.prod hΩ).mem_nhds ⟨hx,hx⟩)).differentiableAt (by norm_num)
  let D:E→L[ℝ]E×E:=(ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)
  let R:(E→L[ℝ]ℝ)→L[ℝ]E:=(InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hKdD:DifferentiableAt ℝ K (D x):=by
    simpa only [D, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply] using hKd
  have hd:DifferentiableAt ℝ (fun y=>K (D y)) x:=
    DifferentiableAt.comp (f := fun y=>D y) (g := K) x hKdD D.differentiableAt
  have hq:QuadraticTaylorAt (fun y=>(2:ℝ) • R (K (D y))) x:=
    (QuadraticTaylorAt.precomp D hKq hKd).postcomp hd ((2:ℝ) • R)
  apply hq.congr
  filter_upwards [hΩ.mem_nhds hx] with y hy
  rw [canonicalRobin_smoothGrad_eq_twice_regular hΩ hb hg hy,smoothGradField_eq_gradient]
  rfl

/-- The actual off-diagonal Green gradient has a quadratic Taylor remainder.
The logarithmic singularity is treated only off its diagonal; the regular
part estimate comes from its genuine harmonic family. -/
theorem canonicalGreen_gradient_quadratic {Ω:Set E} [CompactSpace (closure Ω)]
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {q x:E} (hq:q∈Ω) (hx:x∈Ω) (hne:x≠q) :
    QuadraticTaylorAt (fun z:E×E=>DeGiorgi.smoothGradField
      (fun y=>canonicalGreen hΩ hb hg (y,z.1)) z.2) (q,x) := by
  let L:E×E→ℝ:=fun z=> -Real.log ‖z.2-z.1‖/(2*Real.pi)
  let K:E×E→E→L[ℝ]ℝ:=fun z=>fderiv ℝ (fun y=>regularPartJoint hΩ hb hg (y,z.1)) z.2
  let D:E×E→E→L[ℝ]ℝ:=fun z=>(fderiv ℝ L z).comp (ContinuousLinearMap.inr ℝ E E)
  have hL:∀z∈greenGradientDomain Ω,ContDiffAt ℝ 3 L z:=by
    intro z hz
    have hn:ContDiffAt ℝ 3 (fun z:E×E=>‖z.2-z.1‖) z:=
      (contDiffAt_norm ℝ (sub_ne_zero.mpr hz.2.2)).comp z (contDiffAt_snd.sub contDiffAt_fst)
    exact (hn.log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.2.2))).neg.div_const _
  have hbase:(q,x)∈greenGradientDomain Ω:=⟨hq,hx,hne⟩
  have hD:ContDiffAt ℝ 2 D (q,x):=
    ((hL (q,x) hbase).fderiv_right (by norm_num : (2:ℕ∞ω)+1≤3)).clm_comp contDiffAt_const
  obtain ⟨r,C,hr,hC,hbound⟩:=regularPart_gradient_joint_quadratic hΩ hb hg hholder hα₀ hα₀1 hq hx
  have hKq:QuadraticTaylorAt K (q,x):=QuadraticTaylorAt.of_ball hr hC.le hbound
  have hKd:DifferentiableAt ℝ K (q,x):=
    ((regularPart_spatial_gradient_joint_contDiffOn_one hΩ hb hg hholder hα₀ hα₀1).contDiffAt
      ((hΩ.prod hΩ).mem_nhds ⟨hq,hx⟩)).differentiableAt (by norm_num)
  have hDd:DifferentiableAt ℝ D (q,x):=hD.differentiableAt (by norm_num)
  let R:(E→L[ℝ]ℝ)→L[ℝ]E:=(InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hQ:=((quadraticTaylorAt_of_C2 hD).sub hKq hDd hKd).postcomp (hDd.sub hKd) R
  apply hQ.congr
  filter_upwards [(greenGradientDomain_isOpen hΩ).mem_nhds hbase] with w hw
  have hline:HasFDerivAt (fun y:E=>(w.1,y)) (ContinuousLinearMap.inr ℝ E E) w.2:=by
    simpa only [ContinuousLinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add] using
      ((ContinuousLinearMap.inr ℝ E E).hasFDerivAt (x:=w.2)).add_const (w.1,(0:E))
  have hlog:=((hL w hw).differentiableAt (by norm_num)).hasFDerivAt.comp w.2 hline
  have hreg:DifferentiableAt ℝ (fun y=>regularPartJoint hΩ hb hg (y,w.1)) w.2:=by
    have he:(fun y=>regularPartJoint hΩ hb hg (y,w.1))=greenRegularPart hΩ hb hg w.1 hw.1:=
      funext (regularPartJoint_eq_greenRegularPart hΩ hb hg hw.1)
    rw [he]
    exact ((greenRegularPart_spec hΩ hb hg w.1 hw.1).2.1 w.2 hw.2.1).1.differentiableAt (by norm_num)
  have he:fderiv ℝ (fun y=>canonicalGreen hΩ hb hg (y,w.1)) w.2=D w-K w:=
    (hlog.sub hreg.hasFDerivAt).fderiv
  rw [smoothGradField_eq_gradient]
  change R (fderiv ℝ (fun y=>canonicalGreen hΩ hb hg (y,w.1)) w.2)=R (D w-K w)
  rw [he]

end PlanarArxiv.Construction
