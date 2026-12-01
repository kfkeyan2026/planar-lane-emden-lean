import PaperC2GaussCharts
import AllPathSourceRobinSmoothPartition
import PlanarPDE

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff
namespace PlanarArxiv.BoundaryFlux
open PlanarPDE PlanarPDE.AllPathSourceRobin PlanarPDE.NormalizedBoundary
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- A finite family of genuine graph rectangles covers the entire boundary. -/
theorem C2_finite_boundary_gauss_charts (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) :
    ∃ N : ℕ, ∃ A : Fin N → BoundaryGaussChart D.region,
      frontier D.region ⊆ ⋃ i, (A i).patch := by
  classical
  choose A hA using fun x : frontier D.region => C2_boundary_gauss_chart_at (hg x x.2)
  have hK : IsCompact (frontier D.region) :=
    D.compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨J,hJ⟩ := hK.elim_finite_subcover (fun x => (A x).patch)
    (fun x => (A x).patch_isOpen) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,hA ⟨x,hx⟩⟩)
  let e := J.equivFin
  let B : Fin J.card → BoundaryGaussChart D.region := fun i => A (e.symm i).val
  refine ⟨J.card,B,?_⟩
  intro x hx
  obtain ⟨y,hyJ,hxy⟩ := mem_iUnion₂.mp (hJ hx)
  refine mem_iUnion.mpr ⟨e ⟨y,hyJ⟩,?_⟩
  simpa only [B,Equiv.symm_apply_apply] using hxy

/-- All geometry and all weights are selected from the actual original domain.
The `none` weight is strictly interior; each `some i` weight has compact support
strictly inside its genuine graph rectangle. Their finite sum is one on an
open neighbourhood of the whole closed domain, so differentiating that sum
introduces no artificial boundary contribution. -/
theorem C2_actual_finite_gauss_atlas_partition (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) :
    ∃ N : ℕ, ∃ A : Fin N → BoundaryGaussChart D.region,
      ∃ O : Set Plane, IsOpen O ∧ closure D.region ⊆ O ∧
      ∃ w : Option (Fin N) → Plane → ℝ,
        (∀ i, ContDiff ℝ ∞ (w i)) ∧ (∀ i, HasCompactSupport (w i)) ∧
        (∀ i x, 0 ≤ w i x) ∧ tsupport (w none) ⊆ D.region ∧
        (∀ i, tsupport (w (some i)) ⊆ (A i).patch) ∧
        (∀ x ∈ O, ∑ i, w i x = 1) := by
  classical
  obtain ⟨N,A,hA⟩ := C2_finite_boundary_gauss_charts D hg
  let U : Option (Fin N) → Set Plane := fun i =>
    match i with
    | none => D.region
    | some j => (A j).patch
  have ho : ∀ i, IsOpen (U i) := by
    intro i
    cases i with
    | none => exact D.isOpen
    | some j => exact (A j).patch_isOpen
  have hb : ∀ i, Bornology.IsBounded (U i) := by
    intro i
    cases i with
    | none => exact D.compact.isBounded.subset subset_closure
    | some j => exact (A j).patch_isBounded
  have hcover : closure D.region ⊆ ⋃ i, U i := by
    intro x hx
    by_cases hxi : x ∈ D.region
    · exact mem_iUnion.mpr ⟨none,hxi⟩
    · have hxf : x ∈ frontier D.region := by
        rw [frontier,D.isOpen.interior_eq]
        exact ⟨hx,hxi⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hA hxf)
      exact mem_iUnion.mpr ⟨some i,hi⟩
  obtain ⟨O,hO,hclosed,w,hw,hcompact,hpos,hsupport,hsum⟩ :=
    finite_smooth_partition_near_compact D.compact U ho hb hcover
  exact ⟨N,A,O,hO,hclosed,w,hw,hcompact,hpos,hsupport none,
    fun i => hsupport (some i),hsum⟩

end PlanarArxiv.BoundaryFlux
