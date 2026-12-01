import ReducedAugmentedMovingGradient
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedCorrectionMovingGradient
import PaperReducedCorrectionGradientSource

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedC1
open scoped NNReal
namespace PlanarArxiv.Construction
open NonlinearFixedPoint ProjectedLinear ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual augmented equation supplies both correction source curves
and all source derivatives needed for moving spatial-gradient differentiation.
The multiplier basis moves, so its derivative is retained by the exact source map. -/
theorem augmented_correction_moving_gradients {ι : Type*} [Fintype ι] {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    [CompactSpace (closure Ω)] (p q : ℝ) (hp : 1<p) (hq : 1<q)
    (G : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ)) (hG : ClosedDirichletGraph G)
    (I : (closure Ω →ᵇ ℝ) →L[ℝ] ℝ)
    (B : ℝ → (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ))
    (Q : ℝ → ι → closure Ω →ᵇ ℝ)
    (Z : ℝ → ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (ι → ℝ))
    (SU SV : ℝ → closure Ω →ᵇ ℝ)
    (hB : ContDiffAt ℝ 1 B 0) (hQ : ContDiffAt ℝ 1 Q 0)
    (hZ : ContDiffAt ℝ 1 Z 0) (hSU : ContDiffAt ℝ 1 SU 0) (hSV : ContDiffAt ℝ 1 SV 0)
    (hback : ∀ᶠ t in 𝓝 (0:ℝ),B t=(G (SU t),G (SV t)))
    (hzero : ∀ᶠ t in 𝓝 (0:ℝ),bcfAugmentedMap p q hp hq G I (B t) (Q t) (B t+(Z t).1,(Z t).2)=0)
    (X : ℝ → Plane) (v : Plane) (hX : HasDerivAt X v 0) (hx : X 0∈Ω)
    (hU : ContDiffAt ℝ 2 (closedDatumExtension (Z 0).1.1) (X 0))
    (hV : ContDiffAt ℝ 2 (closedDatumExtension (Z 0).1.2) (X 0)) :
    HasDerivAt (fun t => fderiv ℝ (closedDatumExtension (Z t).1.1) (X t))
      (fderiv ℝ (fun y => closedDatumExtension (deriv (fun t => (Z t).1.1) 0) y+
        fderiv ℝ (closedDatumExtension (Z 0).1.1) y v) (X 0)) 0 ∧
    HasDerivAt (fun t => fderiv ℝ (closedDatumExtension (Z t).1.2) (X t))
      (fderiv ℝ (fun y => closedDatumExtension (deriv (fun t => (Z t).1.2) 0) y+
        fderiv ℝ (closedDatumExtension (Z 0).1.2) y v) (X 0)) 0 := by
  let FU := fun t => correctionSource p hp ((B t).2+(Z t).1.2) (Q t) (Z t).2 (SU t)
  let FV := fun t => correctionSource q hq ((B t).1+(Z t).1.1) (Q t) (Z t).2 (SV t)
  have hsource : ContDiffAt ℝ 1 (fun t => bcfFiniteSource (Q t) (Z t).2) 0 := by
    simp only [bcfFiniteSource_apply]
    apply ContDiffAt.sum
    intro i _
    exact (contDiffAt_pi.mp hZ.snd i).smul (contDiffAt_pi.mp hQ i)
  have hFU : ContDiffAt ℝ 1 FU 0 :=
    (((max_rpow_bcfComposition_contDiff_one hp).contDiffAt.comp 0
      (hB.snd.add hZ.fst.snd)).add hsource).sub hSU
  have hFV : ContDiffAt ℝ 1 FV 0 :=
    (((max_rpow_bcfComposition_contDiff_one hq).contDiffAt.comp 0
      (hB.fst.add hZ.fst.fst)).add hsource).sub hSV
  have he : ∀ᶠ t in 𝓝 (0:ℝ),(Z t).1.1=G (FU t) ∧ (Z t).1.2=G (FV t) := by
    filter_upwards [hback,hzero] with t ht hz
    have heU : (B t).1+(Z t).1.1=G (bcfPositivePower p hp ((B t).2+(Z t).1.2)+
        bcfFiniteSource (Q t) (Z t).2) := sub_eq_zero.mp (congrArg (fun a => a.1.1) hz)
    have heV : (B t).2+(Z t).1.2=G (bcfPositivePower q hq ((B t).1+(Z t).1.1)+
        bcfFiniteSource (Q t) (Z t).2) := sub_eq_zero.mp (congrArg (fun a => a.1.2) hz)
    constructor
    · dsimp [FU,correctionSource]
      rw [map_sub,←heU,ht]
      exact (add_sub_cancel_left (G (SU t)) (Z t).1.1).symm
    · dsimp [FV,correctionSource]
      rw [map_sub,←heV,ht]
      exact (add_sub_cancel_left (G (SV t)) (Z t).1.2).symm
  have hGP (f : closure Ω →ᵇ ℝ) :
      IsH01Poisson Ω (closedDatumExtension f) (closedDatumExtension (G f)) := by
    apply (hG _ _ _ (fun x hx' => closedDatumExtension_apply _ x (subset_closure hx'))
      (closedDatumExtension (G f)).continuous.continuousOn).mp
    intro x
    exact closedDatumExtension_apply _ x x.property
  exact ⟨actual_dirichlet_moving_gradient_hasDerivAt hΩ hb hgraph G hGP FU
    (fun t => (Z t).1.1) (deriv FU 0) (deriv (fun t => (Z t).1.1) 0)
    (hFU.differentiableAt (by norm_num)).hasDerivAt
    (hZ.fst.fst.differentiableAt (by norm_num)).hasDerivAt (he.mono fun _ ht => ht.1) X v hX hx hU,
    actual_dirichlet_moving_gradient_hasDerivAt hΩ hb hgraph G hGP FV
    (fun t => (Z t).1.2) (deriv FV 0) (deriv (fun t => (Z t).1.2) 0)
    (hFV.differentiableAt (by norm_num)).hasDerivAt
    (hZ.fst.snd.differentiableAt (by norm_num)).hasDerivAt (he.mono fun _ ht => ht.2) X v hX hx hV⟩

end PlanarArxiv.Construction
