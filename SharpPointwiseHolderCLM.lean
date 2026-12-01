import SharpOddDiskClosedGraph

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable section
open Set Filter Metric
open scoped Topology NNReal

namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis.Schauder

/-- Pointwise continuous dependence identifies every limit in the stronger
Holder norm, so a pointwise linear Holder-valued family is a bounded operator. -/
theorem exists_boundedHolderCLM_of_pointwise
    {X S F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [MetricSpace S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {α : ℝ≥0} (L : X →ₗ[ℝ] (S → F))
    (hB : ∀ a : X, IsBoundedHolder α (L a))
    (hcont : ∀ s : S, Continuous (fun a : X => L a s)) :
    ∃ T : X →L[ℝ] BoundedHolderSpace (X := S) (F := F) α,
      ∀ (a : X) (s : S), T a s = L a s := by
  let A : X →ₗ[ℝ] BoundedHolderSpace (X := S) (F := F) α :=
    { toFun := fun a => ⟨L a, hB a⟩
      map_add' := by
        intro a b
        apply boundedHolderSpace_ext
        intro s
        exact congrArg (fun f : S → F => f s) (L.map_add a b)
      map_smul' := by
        intro t a
        apply boundedHolderSpace_ext
        intro s
        exact congrArg (fun f : S → F => f s) (L.map_smul t a) }
  have hclosed (fn : ℕ → X) (a : X)
      (H : BoundedHolderSpace (X := S) (F := F) α)
      (ha : Tendsto fn atTop (𝓝 a))
      (hH : Tendsto (fun n => A (fn n)) atTop (𝓝 H)) : H = A a := by
    apply boundedHolderSpace_ext
    intro s
    have hp : Tendsto (fun n => A (fn n) s) atTop (𝓝 (H s)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp hH) ε hε] with n hn
      rw [dist_eq_norm]
      exact (norm_boundedHolderSpace_apply_le (A (fn n) - H) s).trans_lt
        (by simpa only [dist_eq_norm] using hn)
    exact tendsto_nhds_unique hp (((hcont s).tendsto a).comp ha)
  let T := ContinuousLinearMap.ofSeqClosedGraph (g := A) hclosed
  exact ⟨T, fun _ _ => rfl⟩

end RadialPower.SharpSchauder
