import ReducedCanonicalGreenJointGradientIntegrated
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedRegularGradientJointC1Integrated
import ReducedGradientNorm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff

open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.MatchingGreen
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectionBoundaryRegularity.ClassicalBridge ReducedC1
local notation "E" => EuclideanSpace ℝ (Fin 2)

def greenGradientDomain (Ω : Set E) : Set (E × E) :=
  {z | z.1∈Ω ∧ z.2∈Ω ∧ z.2≠z.1}

theorem greenGradientDomain_isOpen {Ω : Set E} (hΩ : IsOpen Ω) :
    IsOpen (greenGradientDomain Ω) :=
  (hΩ.preimage continuous_fst).inter ((hΩ.preimage continuous_snd).inter
    (isOpen_ne_fun continuous_snd continuous_fst))

/-- The original Green spatial gradient is jointly C1 off the diagonal;
the regular part mixed regularity is derived from its harmonic family. -/
theorem canonicalGreen_spatial_gradient_joint_contDiffOn_one
    {Ω : Set E} [CompactSpace (closure Ω)]
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) :
    ContDiffOn ℝ 1
      (fun z : E × E => fderiv ℝ (fun y=>canonicalGreen hΩ hb hgraph (y,z.1)) z.2)
      (greenGradientDomain Ω) := by
  let L : E × E → ℝ := fun z=> -Real.log ‖z.2-z.1‖/(2*Real.pi)
  let R : E × E → E →L[ℝ]ℝ :=
    fun z=>fderiv ℝ (fun y=>regularPartJoint hΩ hb hgraph (y,z.1)) z.2
  have hL : ∀ z∈greenGradientDomain Ω, ContDiffAt ℝ 2 L z := by
    intro z hz
    have hn : ContDiffAt ℝ 2 (fun z : E × E => ‖z.2-z.1‖) z :=
      (contDiffAt_norm ℝ (sub_ne_zero.mpr hz.2.2)).comp z (contDiffAt_snd.sub contDiffAt_fst)
    exact (hn.log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.2.2))).neg.div_const _
  have hR : ContDiffOn ℝ 1 R (Ω ×ˢ Ω) :=
    regularPart_spatial_gradient_joint_contDiffOn_one hΩ hb hgraph hholder hα₀ hα₀1
  intro z hz
  have hRc : ContDiffAt ℝ 1 R z := hR.contDiffAt ((hΩ.prod hΩ).mem_nhds ⟨hz.1,hz.2.1⟩)
  have hDc : ContDiffAt ℝ 1
      (fun w : E × E => (fderiv ℝ L w).comp (ContinuousLinearMap.inr ℝ E E)-R w) z :=
    ((hL z hz).fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).clm_comp contDiffAt_const |>.sub hRc
  apply ContDiffAt.contDiffWithinAt
  apply hDc.congr_of_eventuallyEq
  filter_upwards [(greenGradientDomain_isOpen hΩ).mem_nhds hz] with w hw
  have hline : HasFDerivAt (fun y : E => (w.1,y)) (ContinuousLinearMap.inr ℝ E E) w.2 := by
    simpa only [ContinuousLinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add] using
      ((ContinuousLinearMap.inr ℝ E E).hasFDerivAt (x:=w.2)).add_const (w.1,(0:E))
  have hlog := ((hL w hw).differentiableAt (by norm_num)).hasFDerivAt.comp w.2 hline
  have hreg : DifferentiableAt ℝ
      (fun y=>regularPartJoint hΩ hb hgraph (y,w.1)) w.2 := by
    have he : (fun y=>regularPartJoint hΩ hb hgraph (y,w.1)) =
        greenRegularPart hΩ hb hgraph w.1 hw.1 :=
      funext (regularPartJoint_eq_greenRegularPart hΩ hb hgraph hw.1)
    rw [he]
    exact ((greenRegularPart_spec hΩ hb hgraph w.1 hw.1).2.1 w.2 hw.2.1).1.differentiableAt
      (by norm_num)
  exact (hlog.sub hreg.hasFDerivAt).fderiv

/-- The literal Euclidean gradient field used by the cross stress inherits
the genuine joint C1 regularity of the Green derivative. -/
theorem canonicalGreen_smoothGradField_joint_contDiffOn_one
    {Ω : Set E} [CompactSpace (closure Ω)]
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) :
    ContDiffOn ℝ 1
      (fun z : E × E => DeGiorgi.smoothGradField
        (fun y=>canonicalGreen hΩ hb hgraph (y,z.1)) z.2)
      (greenGradientDomain Ω) := by
  have hc := (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
    (canonicalGreen_spatial_gradient_joint_contDiffOn_one hΩ hb hgraph hholder hα₀ hα₀1)
  convert hc using 1
  funext z
  rw [ReducedEquations.smoothGradField_eq_gradient]
  rfl

end PlanarArxiv.Construction
