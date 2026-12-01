import SharpActualCompactHolderGluing
import SharpOriginalBoundaryPatch
import SharpHolderInteriorJets
import ProjectionClassicalUniqueDiff
import SharpClosedDataTransfer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal

namespace RadialPower.SharpSchauder
open SignedGreen ProjectionWeak ProjectionBoundaryGeometry ProjectionBoundaryRegularity
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original weak Dirichlet solution is C2,alpha on the full closure.
All local estimates are derived from the original forcing and geometry.
The final constant here is qualitative and may depend on the data. -/
theorem original_poisson_global_holder {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {f P : E → ℝ} (hf : Continuous f)
    (hPC : ContDiffOn ℝ 1 P (closure Ω)) (hP : IsH01Poisson Ω f P)
    (hzero : EqOn P (fun _ => 0) (frontier Ω))
    {α Kf : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hHolder : HolderOnWith Kf α f (closure Ω)) :
    ∃ A : ℝ, 0 < A ∧ ActualC2HolderBound (α : ℝ) (closure Ω) P A := by
  classical
  have hUD := finite_C4_uniqueDiffOn_closure hΩ hb hgraph
  have hlocal (x : closure Ω) : ∃ U : Set E, IsOpen U ∧ (x : E) ∈ U ∧
      UniqueDiffOn ℝ (closure Ω ∩ U) ∧
      ∃ A : ℝ, 0 < A ∧ ActualC2HolderBound (α : ℝ) (closure Ω ∩ U) P A := by
    by_cases hx : (x : E) ∈ Ω
    · obtain ⟨r, hr, C, hC, hbound⟩ := isH01Poisson_holder_interior_patch hΩ hb hP
        (hPC.mono subset_closure) hα hα1 (hHolder.mono subset_closure) hx
      refine ⟨ball x r, isOpen_ball, mem_ball_self hr, ?_, C, hC, hbound⟩
      exact hUD.inter isOpen_ball
    · have hfront : (x : E) ∈ frontier Ω := by
        simpa only [frontier, hΩ.interior_eq, Set.mem_sdiff] using And.intro x.property hx
      obtain ⟨U, hU, hxU, hUU, hs⟩ := original_poisson_boundary_holder_patch
        hΩ hb hUD (hgraph x hfront) hα hα1
      exact ⟨U, hU, hxU, hUU, hs hf hPC hP hzero hHolder⟩
  choose U hU hxU hUU hbound using hlocal
  apply compact_actual_holder_gluing hb.isCompact_closure hUD U hU _ hUU α.coe_nonneg hbound
  intro x hx
  exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩

/-- No regularity of a chosen extension is assumed: a continuous extension
is selected internally, and its Holder estimate is used only on the closure. -/
theorem original_poisson_global_holder_on {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x)
    {f P : E → ℝ} (hf : ContinuousOn f (closure Ω))
    (hPC : ContDiffOn ℝ 1 P (closure Ω)) (hP : IsH01Poisson Ω f P)
    (hzero : EqOn P (fun _ => 0) (frontier Ω))
    {α Kf : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (hHolder : HolderOnWith Kf α f (closure Ω)) :
    ∃ A : ℝ, 0 < A ∧ ActualC2HolderBound (α : ℝ) (closure Ω) P A := by
  let F := ProjectedLinear.closedDatumExtension (ProjectedLinear.closedContinuousDatum hb f hf)
  have he : EqOn F f (closure Ω) :=
    ProjectedLinear.closedDatumExtension_datum_eqOn hb f hf
  have hPoisson : IsH01Poisson Ω F P :=
    ProjectedLinear.isH01Poisson_source_congr hΩ hP (he.symm.mono subset_closure)
  have hH : HolderOnWith Kf α F (closure Ω) := by
    intro x hx y hy
    rw [he hx, he hy]
    exact hHolder x hx y hy
  exact original_poisson_global_holder hΩ hb hgraph F.continuous hPC hPoisson hzero hα hα1 hH

end RadialPower.SharpSchauder
