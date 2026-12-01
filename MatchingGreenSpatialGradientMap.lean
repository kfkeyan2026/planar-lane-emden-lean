import MatchingGreenLiftingOperator
import ProjectionClassicalUniqueDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Set V}

/-- The actual spatial derivative of the harmonic extension on the original
closed domain. Unique differentiation comes from the actual finite C4 geometry. -/
def liftingGradientMap (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) (f : liftingData) :
    C(closure Ω,V →L[ℝ] ℝ) :=
  ⟨fun x => fderivWithin ℝ (lifting hΩ hΩb hgraph f) (closure Ω) x,
    ((lifting_spec hΩ hΩb hgraph f).1.continuousOn_fderivWithin
      (finite_C4_uniqueDiffOn_closure hΩ hΩb hgraph) (by norm_num)).domRestrict⟩

theorem liftingGradientMap_sub (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) (f g : liftingData) :
    liftingGradientMap hΩ hΩb hgraph (f-g) =
      liftingGradientMap hΩ hΩb hgraph f-liftingGradientMap hΩ hΩb hgraph g := by
  have hu := finite_C4_uniqueDiffOn_closure hΩ hΩb hgraph
  have he : EqOn (lifting hΩ hΩb hgraph (f-g))
      (fun x => lifting hΩ hΩb hgraph f x-lifting hΩ hΩb hgraph g x) (closure Ω) := by
    intro x hx
    exact congrArg (fun z : C(closure Ω,ℝ) => z ⟨x,hx⟩)
      ((liftingMap hΩ hΩb hgraph).map_sub f g)
  ext x v
  change (fderivWithin ℝ (lifting hΩ hΩb hgraph (f-g)) (closure Ω) x) v = _
  rw [fderivWithin_congr' he x.property,
    fderivWithin_fun_sub (hu x x.property)
      ((lifting_spec hΩ hΩb hgraph f).1.differentiableOn (by norm_num) x x.property)
      ((lifting_spec hΩ hΩb hgraph g).1.differentiableOn (by norm_num) x x.property)]
  rfl

/-- A fixed finite compact-data estimate controls the actual uniform spatial
gradient norm of every harmonic extension. -/
theorem liftingGradientMap_uniform_norm (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) :
    letI : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩb.isCompact_closure
    ∃ K : Set V, IsCompact K ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (f : liftingData) (M : ℝ), 0 ≤ M →
      (∀ x ∈ K, ∀ n : ℕ, n ≤ 4 → ‖iteratedFDeriv ℝ n (f : V → ℝ) x‖ ≤ M) →
      ‖liftingGradientMap hΩ hΩb hgraph f‖ ≤ C*M := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩb.isCompact_closure
  obtain ⟨K,hK,C,hC,hb⟩ := lifting_uniform_jets hΩ hΩb hgraph
    (show (0:ℝ)<1/2 by norm_num) (show (1:ℝ)/2<1 by norm_num)
  refine ⟨K,hK,C,hC,?_⟩
  intro f M hM hf
  apply (ContinuousMap.norm_le _ (mul_nonneg hC.le hM)).mpr
  intro x
  change ‖fderivWithin ℝ (lifting hΩ hΩb hgraph f) (closure Ω) x‖ ≤ C*M
  have hi := (hb f M hM hf 1 (by omega)).1 x x.property
  simpa only [norm_iteratedFDerivWithin_one _
    (finite_C4_uniqueDiffOn_closure hΩ hΩb hgraph x x.property)] using hi

end RadialPower.MatchingGreen


