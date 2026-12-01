import Mathlib

set_option backward.isDefEq.respectTransparency false

namespace RadialPower.ProjectedLinear

open MeasureTheory
open scoped ENNReal

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem memLp_union
    {s t : Set E} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {p : ℝ≥0∞} {f : E → ℝ}
    (hfs : MemLp f p (volume.restrict s))
    (hft : MemLp f p (volume.restrict t)) :
    MemLp f p (volume.restrict (s ∪ t)) := by
  classical
  have hsind : MemLp (s.indicator f) p volume :=
    (memLp_indicator_iff_restrict hs).2 hfs
  have htind : MemLp (t.indicator f) p volume :=
    (memLp_indicator_iff_restrict ht).2 hft
  have hcut : MemLp (sᶜ.indicator (t.indicator f)) p volume :=
    htind.indicator hs.compl
  have heq :
      (s ∪ t).indicator f =
        s.indicator f + sᶜ.indicator (t.indicator f) := by
    funext x
    by_cases hxs : x ∈ s <;>
      by_cases hxt : x ∈ t <;>
        simp [Set.indicator, hxs, hxt]
  apply (memLp_indicator_iff_restrict (hs.union ht)).1
  rw [heq]
  exact hsind.add hcut

theorem memLp_finite_open_cover
    {ι : Type*} [Fintype ι]
    {Ω : Set E} (hΩ : IsOpen Ω)
    (U : ι → Set E) (hU : ∀ i, IsOpen (U i))
    (hcover : Ω ⊆ ⋃ i, U i)
    {p : ℝ≥0∞} {f : E → ℝ}
    (hf : ∀ i, MemLp f p (volume.restrict (Ω ∩ U i))) :
    MemLp f p (volume.restrict Ω) := by
  classical
  have hfinite :
      ∀ s : Finset ι,
        MeasurableSet (⋃ i ∈ s, Ω ∩ U i) ∧
          MemLp f p (volume.restrict (⋃ i ∈ s, Ω ∩ U i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        have hz : MemLp ((∅ : Set E).indicator f) p volume := by
          simp
        have he : MemLp f p (volume.restrict (∅ : Set E)) :=
          (memLp_indicator_iff_restrict MeasurableSet.empty).1 hz
        simp
    | @insert a s ha ih =>
        have heq :
            (⋃ i ∈ insert a s, Ω ∩ U i) =
              (Ω ∩ U a) ∪ (⋃ i ∈ s, Ω ∩ U i) := by
          ext x
          simp
        rw [heq]
        have hA : MeasurableSet (Ω ∩ U a) :=
          hΩ.measurableSet.inter (hU a).measurableSet
        exact ⟨hA.union ih.1, memLp_union hA ih.1 (hf a) ih.2⟩
  have hsub :
      Ω ⊆ ⋃ i ∈ (Finset.univ : Finset ι), Ω ∩ U i := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hx)
    exact Set.mem_iUnion.mpr
      ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_univ i, ⟨hx, hi⟩⟩⟩
  exact (hfinite Finset.univ).2.mono_measure
    (Measure.restrict_mono_set volume hsub)

end RadialPower.ProjectedLinear
