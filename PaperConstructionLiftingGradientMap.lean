import PaperConstructionUniformLifting
import PaperC2UniqueDiff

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

/-- The actual spatial derivative of the harmonic extension on the original
closed domain. Unique differentiation comes from the actual finite C2 geometry. -/
def liftingGradientMap (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) (f : liftingData) :
    C(closure Ω,V →L[ℝ] ℝ) :=
  ⟨fun x => fderivWithin ℝ (harmonicLift hΩ hΩb hgraph f) (closure Ω) x,
    ((lifting_closed_spec hΩ hΩb hgraph hholder hα₀ hα₀1 f).1.continuousOn_fderivWithin
      (finite_C2_uniqueDiffOn_closure hΩ hgraph) (by norm_num)).domRestrict⟩

theorem liftingGradientMap_sub (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) (f g : liftingData) :
    liftingGradientMap hΩ hΩb hgraph hholder hα₀ hα₀1 (f-g) =
      liftingGradientMap hΩ hΩb hgraph hholder hα₀ hα₀1 f-liftingGradientMap hΩ hΩb hgraph hholder hα₀ hα₀1 g := by
  have hu := finite_C2_uniqueDiffOn_closure hΩ hgraph
  have he : EqOn (harmonicLift hΩ hΩb hgraph (f-g))
      (fun x => harmonicLift hΩ hΩb hgraph f x-harmonicLift hΩ hΩb hgraph g x) (closure Ω) := by
    intro x hx
    exact congrArg (fun z : C(closure Ω,ℝ) => z ⟨x,hx⟩)
      ((liftingMap hΩ hΩb hgraph).map_sub f g)
  ext x v
  change (fderivWithin ℝ (harmonicLift hΩ hΩb hgraph (f-g)) (closure Ω) x) v = _
  rw [fderivWithin_congr' he x.property,
    fderivWithin_fun_sub (hu x x.property)
      ((lifting_closed_spec hΩ hΩb hgraph hholder hα₀ hα₀1 f).1.differentiableOn (by norm_num) x x.property)
      ((lifting_closed_spec hΩ hΩb hgraph hholder hα₀ hα₀1 g).1.differentiableOn (by norm_num) x x.property)]
  rfl

/-- A fixed finite compact-data estimate controls the actual uniform spatial
gradient norm of every harmonic extension. -/
theorem liftingGradientMap_uniform_norm (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) :
    letI : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩb.isCompact_closure
    ∃ K : Set V, IsCompact K ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (f : liftingData) (M : ℝ), 0 ≤ M →
      (∀ x ∈ K, ∀ n : ℕ, n ≤ 4 → ‖iteratedFDeriv ℝ n (f : V → ℝ) x‖ ≤ M) →
      ‖liftingGradientMap hΩ hΩb hgraph hholder hα₀ hα₀1 f‖ ≤ C*M := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩb.isCompact_closure
  obtain ⟨K,hK,C,hC,hb⟩ := uniform_harmonic_lifting_bound hΩ hΩb hgraph hholder hα₀ hα₀1 le_rfl
  refine ⟨K,hK,C,hC,?_⟩
  intro f M hM hf
  apply (ContinuousMap.norm_le _ (mul_nonneg hC.le hM)).mpr
  intro x
  change ‖fderivWithin ℝ (harmonicLift hΩ hΩb hgraph f) (closure Ω) x‖ ≤ C*M
  have hspec := lifting_closed_spec hΩ hΩb hgraph hholder hα₀ hα₀1 f
  have hi := (hb f f.property M hM hf (harmonicLift hΩ hΩb hgraph f)
    hspec.1 hspec.2.1 hspec.2.2 1 (by omega)).1 x x.property
  simpa only [norm_iteratedFDerivWithin_one _
    (finite_C2_uniqueDiffOn_closure hΩ hgraph x x.property)] using hi

end PlanarArxiv.Construction


