import NormalizedBoundaryComparisonDensity
import Mathlib.Topology.MetricSpace.Thickening

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.NormalizedBoundary

/-- A single measurable comparison set works for both components. -/
def PairComparisonSetAt (Ω : Set Plane) (u v : Plane → ℝ) (γ : ℝ) (x : Plane) : Prop :=
  ∃ I : Set Plane, MeasurableSet I ∧ I ⊆ Ω ∧ γ ≤ volume.real I ∧
    ∀ y ∈ I, u x ≤ u y ∧ v x ≤ v y

theorem PairComparisonSetAt.components {Ω : Set Plane} {u v : Plane → ℝ} {γ : ℝ}
    {x : Plane} (h : PairComparisonSetAt Ω u v γ x) :
    ComparisonSetAt Ω u γ x ∧ ComparisonSetAt Ω v γ x := by
  obtain ⟨I,hI,hsub,hvol,hcmp⟩ := h
  exact ⟨⟨I,hI,hsub,hvol,fun y hy => (hcmp y hy).1⟩,
    ⟨I,hI,hsub,hvol,fun y hy => (hcmp y hy).2⟩⟩

/-- A finite frontier cover makes local geometric comparison sets uniform over
an arbitrary family of pairs. The local neighborhoods and target sets must
precede the family parameter, so the resulting constants do as well. -/
theorem uniform_pair_comparison_from_local_sets (D : Domain)
    {ι : Type*} (u v : ι → Plane → ℝ)
    (hlocal : ∀ x ∈ frontier D.region,
      ∃ U I : Set Plane, IsOpen U ∧ x ∈ U ∧ MeasurableSet I ∧ I ⊆ D.region ∧
        0 < volume.real I ∧ ∀ t : ι, ∀ z ∈ D.region ∩ U, ∀ y ∈ I,
          u t z ≤ u t y ∧ v t z ≤ v t y) :
    ∃ δ γ : ℝ, 0 < δ ∧ 0 < γ ∧ 2*δ ≤ 1 ∧ ∀ t : ι,
      ∀ x ∈ interiorBoundaryLayer D.region (2*δ),
        PairComparisonSetAt D.region (u t) (v t) γ x := by
  classical
  choose U I hU hxU hI hID hIpos hcmp using
    (fun x : frontier D.region => hlocal x x.property)
  have hcompact : IsCompact (frontier D.region) :=
    D.compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨F,hcover⟩ := hcompact.elim_finite_subcover U hU (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩)
  have hF : F.Nonempty := by
    obtain ⟨x,hx⟩ := domain_frontier_nonempty D
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨hjF,_⟩ := mem_iUnion.mp hj
    exact ⟨j,hjF⟩
  let γ : ℝ := F.inf' hF (fun j => volume.real (I j))
  have hγ : 0 < γ := by
    apply Finset.inf'_induction hF
    · intro a ha b hb
      exact lt_min ha hb
    · intro j _
      exact hIpos j
  let O : Set Plane := ⋃ j ∈ F,U j
  have hO : IsOpen O := isOpen_iUnion (fun j => isOpen_iUnion (fun _ => hU j))
  obtain ⟨r,hr,hthick⟩ := hcompact.exists_thickening_subset_open hO hcover
  let δ : ℝ := min (r/2) (1/2)
  have hδ : 0 < δ := lt_min (half_pos hr) (by norm_num)
  have hdr : 2*δ ≤ r := by dsimp [δ]; linarith [min_le_left (r/2) (1/2)]
  have hd1 : 2*δ ≤ 1 := by dsimp [δ]; linarith [min_le_right (r/2) (1/2)]
  refine ⟨δ,γ,hδ,hγ,hd1,?_⟩
  intro t x hx
  have hxo : x ∈ O := hthick ((mem_thickening_iff_infDist_lt (domain_frontier_nonempty D)).mpr
    (hx.2.trans_le hdr))
  obtain ⟨j,hj⟩ := mem_iUnion.mp hxo
  obtain ⟨hjF,hxUj⟩ := mem_iUnion.mp hj
  exact ⟨I j,hI j,hID j,Finset.inf'_le _ hjF,
    fun y hy => hcmp j t x ⟨hx.1,hxUj⟩ y hy⟩

end PlanarPDE.NormalizedBoundary
