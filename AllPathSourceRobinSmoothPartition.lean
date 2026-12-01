import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff Manifold

namespace PlanarPDE.AllPathSourceRobin

local notation "V" => EuclideanSpace Real (Fin 2)

theorem finite_smooth_partition_near_compact
    {ι : Type*} [Fintype ι] {K : Set V} (hK : IsCompact K)
    (U : ι → Set V) (hU : ∀ i, IsOpen (U i))
    (hUb : ∀ i, Bornology.IsBounded (U i)) (hcover : K ⊆ ⋃ i, U i) :
    ∃ O : Set V, IsOpen O ∧ K ⊆ O ∧
      ∃ w : ι → V → Real,
        (∀ i, ContDiff Real ∞ (w i)) ∧ (∀ i, HasCompactSupport (w i)) ∧
        (∀ i x, 0 ≤ w i x) ∧ (∀ i, tsupport (w i) ⊆ U i) ∧
        (∀ x ∈ O, ∑ i, w i x = 1) := by
  obtain ⟨L, hL, hKL, hLU⟩ :=
    exists_compact_between hK (isOpen_iUnion hU) hcover
  obtain ⟨f, hf⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate
      𝓘(Real, V) hL.isClosed U hU hLU
  refine ⟨interior L, isOpen_interior, hKL, (fun i => f i), ?_, ?_, ?_, hf, ?_⟩
  · intro i
    exact contMDiff_iff_contDiff.mp (f i).contMDiff
  · intro i
    exact isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_tsupport (f i), (hUb i).subset (hf i)⟩
  · intro i x
    exact f.nonneg i x
  · intro x hx
    simpa only [finsum_eq_sum_of_fintype] using
      f.sum_eq_one (interior_subset hx)

end PlanarPDE.AllPathSourceRobin
