import SignedGreenExteriorDerivative
import SignedGreenLocalizedClassical
import SignedGreenBoundedDirichletC1

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.AllPathSourceRobin
open RadialPower.SignedGreen RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A compact interior source cutoff gives a genuine boundary-gradient
bound by the original L1 source mass; the constant precedes the source. -/
theorem localized_green_boundary_gradient_bound {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (χ : E→ℝ) (hχ : Continuous χ) (hs : tsupport χ⊆Ω) :
    ∃C : ℝ,0<C ∧ ∀f : E→ℝ,IntegrableOn f Ω → ∀x∈frontier Ω,
      ‖fderivWithin ℝ (fun z=>∫y in Ω,(χ y*canonicalGreen hΩ hb hg (z,y))*f y)
        (closure Ω) x‖ ≤ C*(∫y in Ω,|f y|) := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  let : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  have hsep : Disjoint (frontier Ω) (tsupport χ) := by
    apply disjoint_left.mpr
    intro x hx hxχ
    exact (hΩ.frontier_eq ▸ hx).2 (hs hxχ)
  let k : C((frontier Ω) × (closure Ω),E→L[ℝ]ℝ) :=
    ⟨fun z=>χ z.2 • canonicalSpatialDerivative hΩ hb hg (z.1,z.2),
      localized_canonicalDerivative_continuous hΩ hb hg frontier_subset_closure χ hχ hs hsep⟩
  refine ⟨‖k‖+1,by positivity,?_⟩
  intro f hf x hx
  rw [original_localized_green_fderivWithin hΩ hb hg χ hχ hs hf
    (frontier_subset_closure hx) (fun h=>disjoint_left.mp hsep hx h)]
  have hmajor : IntegrableOn (fun y=>(‖k‖+1)*|f y|) Ω := hf.abs.const_mul _
  have hpoint : ∀ᵐy∂volume.restrict Ω,
      ‖f y • (χ y • canonicalSpatialDerivative hΩ hb hg (x,y))‖≤(‖k‖+1)*|f y| := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    have hh := ContinuousMap.norm_coe_le_norm k (⟨x,hx⟩,⟨y,subset_closure hy⟩)
    change ‖χ y • canonicalSpatialDerivative hΩ hb hg (x,y)‖≤‖k‖ at hh
    rw [norm_smul,Real.norm_eq_abs,mul_comm (‖k‖+1)]
    exact mul_le_mul_of_nonneg_left (hh.trans (by linarith)) (abs_nonneg _)
  have hh := norm_integral_le_of_norm_le hmajor hpoint
  simpa only [integral_const_mul] using hh

end PlanarPDE.AllPathSourceRobin
