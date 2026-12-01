import ReducedCorrectionGradientSource
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedCorrectionGradientFamily
import NonlinearBCFAugmentedMap

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedC1
open scoped NNReal
namespace PlanarArxiv.Construction
open NonlinearFixedPoint ProjectedLinear ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual correction source, formed from the total positive power,
the moving multiplier basis and the original raw background source. -/
def correctionSource {Y ι : Type*} [TopologicalSpace Y] [CompactSpace Y] [Fintype ι]
    (p : ℝ) (hp : 1 < p) (total : Y →ᵇ ℝ) (Q : ι → Y →ᵇ ℝ)
    (c : ι → ℝ) (raw : Y →ᵇ ℝ) : Y →ᵇ ℝ :=
  bcfPositivePower p hp total + bcfFiniteSource Q c - raw

theorem correctionSource_contDiffOn {X Y ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace Y] [CompactSpace Y] [Fintype ι]
    (p : ℝ) (hp : 1 < p) {U : Set X}
    (total raw : X → Y →ᵇ ℝ) (Q : X → ι → Y →ᵇ ℝ) (c : X → ι → ℝ)
    (ht : ContDiffOn ℝ 1 total U) (hr : ContDiffOn ℝ 1 raw U)
    (hQ : ContDiffOn ℝ 1 Q U) (hc : ContDiffOn ℝ 1 c U) :
    ContDiffOn ℝ 1 (fun t => correctionSource p hp (total t) (Q t) (c t) (raw t)) U := by
  have hsource : ContDiffOn ℝ 1 (fun t => bcfFiniteSource (Q t) (c t)) U := by
    simp only [bcfFiniteSource_apply]
    apply ContDiffOn.sum
    intro i _
    exact (contDiffOn_pi.mp hc i).smul (contDiffOn_pi.mp hQ i)
  exact (((max_rpow_bcfComposition_contDiff_one hp).comp_contDiffOn ht).add hsource).sub hr

/-- The original augmented zero equation and the background Dirichlet
identity produce the genuine correction Poisson equations. No Laplacian
is applied to an arbitrary bounded continuous parameter value. -/
theorem correctionSource_isH01Poisson {ι : Type*} [Fintype ι]
    {Ω : Set E} [CompactSpace (closure Ω)]
    (p q : ℝ) (hp : 1 < p) (hq : 1 < q)
    (G : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ)) (hG : ClosedDirichletGraph G)
    (I : (closure Ω →ᵇ ℝ) →L[ℝ] ℝ)
    (B W : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ))
    (Q : ι → closure Ω →ᵇ ℝ) (c : ι → ℝ) (SU SV : closure Ω →ᵇ ℝ)
    (hback : B = (G SU,G SV))
    (hzero : bcfAugmentedMap p q hp hq G I B Q (B+W,c)=0) :
    IsH01Poisson Ω (closedDatumExtension (correctionSource p hp (B.2+W.2) Q c SU))
      (closedDatumExtension W.1) ∧
    IsH01Poisson Ω (closedDatumExtension (correctionSource q hq (B.1+W.1) Q c SV))
      (closedDatumExtension W.2) := by
  have heU : B.1+W.1=G (bcfPositivePower p hp (B.2+W.2)+bcfFiniteSource Q c) :=
    sub_eq_zero.mp (congrArg (fun z => z.1.1) hzero)
  have heV : B.2+W.2=G (bcfPositivePower q hq (B.1+W.1)+bcfFiniteSource Q c) :=
    sub_eq_zero.mp (congrArg (fun z => z.1.2) hzero)
  have hwu : W.1=G (correctionSource p hp (B.2+W.2) Q c SU) := by
    rw [correctionSource,map_sub,←heU,hback]
    exact (add_sub_cancel_left (G SU) W.1).symm
  have hwv : W.2=G (correctionSource q hq (B.1+W.1) Q c SV) := by
    rw [correctionSource,map_sub,←heV,hback]
    exact (add_sub_cancel_left (G SV) W.2).symm
  constructor
  · apply (hG _ _ _ (fun x hx => closedDatumExtension_apply _ x (subset_closure hx))
      (closedDatumExtension W.1).continuous.continuousOn).mp
    intro x
    rw [closedDatumExtension_apply W.1 x x.property,hwu]
  · apply (hG _ _ _ (fun x hx => closedDatumExtension_apply _ x (subset_closure hx))
      (closedDatumExtension W.2).continuous.continuousOn).mp
    intro x
    rw [closedDatumExtension_apply W.2 x x.property,hwv]

/-- Supremum-norm C1 of the actual ingredients and the exact augmented
equation imply C1 dependence of both full closed spatial gradients. -/
theorem correction_gradient_family_contDiffOn {X ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι] {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C2GraphBoundaryAt Ω x)
    [CompactSpace (closure Ω)] {U : Set X}
    (p q : ℝ) (hp : 1 < p) (hq : 1 < q)
    (G : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ)) (hG : ClosedDirichletGraph G)
    (I : (closure Ω →ᵇ ℝ) →L[ℝ] ℝ)
    (B : X → (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ))
    (Q : X → ι → closure Ω →ᵇ ℝ)
    (Z : X → ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (ι → ℝ))
    (SU SV : X → closure Ω →ᵇ ℝ)
    (hB : ContDiffOn ℝ 1 B U) (hQ : ContDiffOn ℝ 1 Q U)
    (hZ : ContDiffOn ℝ 1 Z U) (hSU : ContDiffOn ℝ 1 SU U) (hSV : ContDiffOn ℝ 1 SV U)
    (hback : ∀ t∈U,B t=(G (SU t),G (SV t)))
    (hzero : ∀ t∈U,bcfAugmentedMap p q hp hq G I (B t) (Q t) (B t+(Z t).1,(Z t).2)=0) :
    ∃ GU GV : X → closure Ω →ᵇ (E →L[ℝ] ℝ),
      ContDiffOn ℝ 1 GU U ∧ ContDiffOn ℝ 1 GV U ∧
      ∀ t∈U,∀ x:closure Ω,
        GU t x=fderivWithin ℝ (closedDatumExtension (Z t).1.1) (closure Ω) x ∧
        GV t x=fderivWithin ℝ (closedDatumExtension (Z t).1.2) (closure Ω) x := by
  let FU := fun t => correctionSource p hp ((B t).2+(Z t).1.2) (Q t) (Z t).2 (SU t)
  let FV := fun t => correctionSource q hq ((B t).1+(Z t).1.1) (Q t) (Z t).2 (SV t)
  have hFU : ContDiffOn ℝ 1 FU U :=
    correctionSource_contDiffOn p hp _ _ _ _ (hB.snd.add hZ.fst.snd) hSU hQ hZ.snd
  have hFV : ContDiffOn ℝ 1 FV U :=
    correctionSource_contDiffOn q hq _ _ _ _ (hB.fst.add hZ.fst.fst) hSV hQ hZ.snd
  have hP t (ht : t∈U) := correctionSource_isH01Poisson p q hp hq G hG I
    (B t) (Z t).1 (Q t) (Z t).2 (SU t) (SV t) (hback t ht) (hzero t ht)
  obtain ⟨GU,hGU,heU⟩ := actual_poisson_gradient_family_contDiffOn hΩ hb hgraph FU
    (fun t => closedDatumExtension (Z t).1.1) hFU (fun t ht => (hP t ht).1)
    (fun t _ => (closedDatumExtension (Z t).1.1).continuous.continuousOn)
  obtain ⟨GV,hGV,heV⟩ := actual_poisson_gradient_family_contDiffOn hΩ hb hgraph FV
    (fun t => closedDatumExtension (Z t).1.2) hFV (fun t ht => (hP t ht).2)
    (fun t _ => (closedDatumExtension (Z t).1.2).continuous.continuousOn)
  exact ⟨GU,GV,hGU,hGV,fun t ht x => ⟨heU t ht x,heV t ht x⟩⟩

end PlanarArxiv.Construction
