import ProjectionActualHolderJets
import ProjectionClassicalGlobalJetBounds

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Set
open scoped Topology ContDiff

namespace RadialPower.SharpSchauder
open ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Local estimates for the same original function give actual global jets.
The function need only be regular relative to the compact set. -/
theorem compact_actual_holder_gluing {ι : Type*} {S : Set E}
    (hS : IsCompact S) (hUD : UniqueDiffOn ℝ S)
    (U : ι → Set E) (hU : ∀ i, IsOpen (U i)) (hc : S ⊆ ⋃ i, U i)
    (hUDlocal : ∀ i, UniqueDiffOn ℝ (S ∩ U i))
    {α : ℝ} (hα : 0 ≤ α) {P : E → ℝ}
    (hlocal : ∀ i, ∃ A : ℝ, 0 < A ∧ ActualC2HolderBound α (S ∩ U i) P A) :
    ∃ C : ℝ, 0 < C ∧ ActualC2HolderBound α S P C := by
  classical
  choose A hA hbound using hlocal
  obtain ⟨C, hC, hjets⟩ := compact_actual_within_jets_bound hS U hU hc A hα
  have hj := hjets 2 P (fun _ => P) 1 zero_le_one
    (fun _ _ _ => rfl)
    (fun i n hn x hx => by
      simpa only [mul_one] using ((hbound i).iterated_jets (hUDlocal i)).1 x hx n hn)
    (fun i n hn x hx y hy => by
      simpa only [mul_one] using ((hbound i).iterated_jets (hUDlocal i)).2 x hx y hy n hn)
  have hC2 : ContDiffOn ℝ 2 P S := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc hx)
    exact (contDiffWithinAt_inter ((hU i).mem_nhds hi)).mp
      ((hbound i).1 x ⟨hx, hi⟩)
  refine ⟨C, hC, hC2, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, ?_, ?_⟩
    · simpa only [mul_one, norm_iteratedFDerivWithin_zero] using (hj 0 (by omega)).1 x hx
    · simpa only [mul_one, norm_iteratedFDerivWithin_one P (hUD x hx)] using
        (hj 1 (by omega)).1 x hx
    · simpa only [mul_one] using (hj 2 le_rfl).1 x hx
  · intro x hx y hy
    refine ⟨?_, ?_, ?_⟩
    · simpa only [mul_one, ← dist_eq_norm, dist_iteratedFDerivWithin_zero] using
        (hj 0 (by omega)).2 x hx y hy
    · simpa only [mul_one, ← dist_eq_norm,
        dist_iteratedFDerivWithin_one P P (hUD x hx) (hUD y hy)] using
        (hj 1 (by omega)).2 x hx y hy
    · simpa only [mul_one] using (hj 2 le_rfl).2 x hx y hy

end RadialPower.SharpSchauder
