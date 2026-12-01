import PaperConstructionGreenGradient
import PaperConstructionGreenData
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower.MatchingGreen
open scoped NNReal

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

namespace PlanarArxiv.Construction

open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {Ω : Set V}

private def logKernel (z : V × V) : ℝ :=
  -Real.log ‖z.1 - z.2‖ / (2 * Real.pi)

private theorem logKernel_contDiffAt {z : V × V} (hne : z.1 ≠ z.2) :
    ContDiffAt ℝ 2 logKernel z := by
  have hn : ContDiffAt ℝ 2 (fun y : V × V => ‖y.1 - y.2‖) z :=
    (contDiffAt_norm ℝ (sub_ne_zero.mpr hne)).comp z
      (contDiffAt_fst.sub contDiffAt_snd)
  exact (hn.log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))).neg.div_const _

private theorem regularPartJoint_spatial_contDiffWithinAt
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {ξ x : V} (hξ : ξ ∈ Ω) (hx : x ∈ closure Ω) :
    ContDiffWithinAt ℝ 2
      (fun y => regularPartJoint hΩ hb hgraph (y, ξ)) (closure Ω) x := by
  have he :
      (fun y => regularPartJoint hΩ hb hgraph (y, ξ)) =
        greenRegularPart hΩ hb hgraph ξ hξ :=
    funext (regularPartJoint_eq_greenRegularPart hΩ hb hgraph hξ)
  rw [he]
  exact (greenRegularPart_closed_C2 hΩ hb hgraph hholder hα₀ hα₀1 hξ) x hx

theorem canonicalGreen_spatial_contDiffWithinAt
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {ξ x : V} (hξ : ξ ∈ Ω) (hx : x ∈ closure Ω) (hne : x ≠ ξ) :
    ContDiffWithinAt ℝ 1
      (fun y => canonicalGreen hΩ hb hgraph (y, ξ)) (closure Ω) x := by
  have hi : ContDiffAt ℝ 2 (fun y : V => (y, ξ)) x :=
    contDiffAt_id.prodMk contDiffAt_const
  have hk : ContDiffAt ℝ 2 (fun y : V => logKernel (y, ξ)) x :=
    (logKernel_contDiffAt (z := (x, ξ)) hne).comp
      (f := fun y : V => (y, ξ)) x hi
  have hr :=
    regularPartJoint_spatial_contDiffWithinAt hΩ hb hgraph hholder hα₀ hα₀1 hξ hx
  exact (hk.contDiffWithinAt.sub hr).of_le (by norm_num)

def closedGreenJetMap
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    (z : closure Ω × V) : ℝ × (V →L[ℝ] ℝ) :=
  (canonicalGreen hΩ hb hgraph (z.1, z.2),
    fderivWithin ℝ
      (fun y => canonicalGreen hΩ hb hgraph (y, z.2))
      (closure Ω) z.1)

private theorem canonicalGreen_spatial_fderivWithin
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {ξ : V} (hξ : ξ ∈ Ω) (x : closure Ω) (hne : (x : V) ≠ ξ) :
    fderivWithin ℝ
        (fun y => canonicalGreen hΩ hb hgraph (y, ξ)) (closure Ω) x =
      (fderiv ℝ logKernel ((x : V), ξ)).comp
          (ContinuousLinearMap.inl ℝ V V) -
        regularPartGradientMap hΩ hb hgraph hholder hα₀ hα₀1 ξ x := by
  have hud :=
    finite_C2_uniqueDiffOn_closure hΩ hgraph (x : V) x.property
  have hi :
      HasFDerivAt (fun y : V => (y, ξ))
        (ContinuousLinearMap.inl ℝ V V) (x : V) := by
    have hid :
        HasFDerivAt (fun y : V => y)
          (ContinuousLinearMap.id ℝ V) (x : V) :=
      hasFDerivAt_id (𝕜 := ℝ) (x : V)
    have hconst :
        HasFDerivAt (fun _ : V => ξ) (0 : V →L[ℝ] V) (x : V) :=
      hasFDerivAt_const ξ (x : V)
    simpa [ContinuousLinearMap.inl] using hid.prodMk hconst
  have hk' :
      HasFDerivAt (fun y : V => logKernel (y, ξ))
        ((fderiv ℝ logKernel ((x : V), ξ)).comp
          (ContinuousLinearMap.inl ℝ V V)) (x : V) :=
    ((logKernel_contDiffAt (z := ((x : V), ξ)) hne).differentiableAt
      (by norm_num)).hasFDerivAt.comp
        (f := fun y : V => (y, ξ)) (x : V) hi
  have hr :=
    (regularPartJoint_spatial_contDiffWithinAt hΩ hb hgraph hholder hα₀ hα₀1 hξ
      x.property).differentiableWithinAt (by norm_num)
  rw [regularPartGradientMap_apply hΩ hb hgraph hholder hα₀ hα₀1 hξ]
  exact (hk'.hasFDerivWithinAt.sub hr.hasFDerivWithinAt).fderivWithin hud

theorem closedGreenJetMap_continuousOn [CompactSpace (closure Ω)]
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) :
    ContinuousOn (closedGreenJetMap hΩ hb hgraph)
      {z : closure Ω × V | z.2 ∈ Ω ∧ (z.1 : V) ≠ z.2} := by
  let s : Set (closure Ω × V) :=
    {z | z.2 ∈ Ω ∧ (z.1 : V) ≠ z.2}
  have hp : Continuous (fun z : closure Ω × V => ((z.1 : V), z.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hk : ContinuousOn
      (fun z : closure Ω × V => logKernel ((z.1 : V), z.2)) s := by
    intro z hz
    exact ((logKernel_contDiffAt
      (z := ((z.1 : V), z.2)) hz.2).continuousAt.comp
        (f := fun z : closure Ω × V => ((z.1 : V), z.2))
        hp.continuousAt).continuousWithinAt
  have hkd : ContinuousOn
      (fun z : closure Ω × V =>
        (fderiv ℝ logKernel ((z.1 : V), z.2)).comp
          (ContinuousLinearMap.inl ℝ V V)) s := by
    intro z hz
    have hc :=
      (logKernel_contDiffAt
        (z := ((z.1 : V), z.2)) hz.2).continuousAt_fderiv (by norm_num)
    exact ((hc.comp
      (f := fun z : closure Ω × V => ((z.1 : V), z.2))
      hp.continuousAt).clm_comp continuousAt_const).continuousWithinAt
  have hr : ContinuousOn
      (fun z : closure Ω × V => regularPartMap hΩ hb hgraph z.2 z.1) s :=
    (((regularPartMap_differentiableOn hΩ hb hgraph).continuousOn.comp
      continuous_snd.continuousOn (fun _ hz => hz.1)).eval
        continuous_fst.continuousOn)
  have hrg : ContinuousOn
      (fun z : closure Ω × V =>
        regularPartGradientMap hΩ hb hgraph hholder hα₀ hα₀1 z.2 z.1) s :=
    ((regularPartGradientMap_continuousOn hΩ hb hgraph hholder hα₀ hα₀1).comp
      continuous_snd.continuousOn (fun _ hz => hz.1)).eval
        continuous_fst.continuousOn
  have hc := (hk.sub hr).prodMk (hkd.sub hrg)
  apply hc.congr
  intro z hz
  symm
  change
    (logKernel ((z.1 : V), z.2) - regularPartMap hΩ hb hgraph z.2 z.1,
      (fderiv ℝ logKernel ((z.1 : V), z.2)).comp
          (ContinuousLinearMap.inl ℝ V V) -
        regularPartGradientMap hΩ hb hgraph hholder hα₀ hα₀1 z.2 z.1) =
      closedGreenJetMap hΩ hb hgraph z
  apply Prod.ext
  · dsimp [closedGreenJetMap, canonicalGreen, logKernel]
    rw [regularPartJoint_eq_map hΩ hb hgraph hz.1 z.1]
  · exact (canonicalGreen_spatial_fderivWithin
      hΩ hb hgraph hholder hα₀ hα₀1 hz.1 z.1 hz.2).symm

end PlanarArxiv.Construction
