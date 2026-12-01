import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

namespace RadialPower.SignedGreen

theorem uniform_limit_of_summable_increments
    {X F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    {s : Set X} {f : ℕ → X → F} {a : ℕ → ℝ}
    (ha : Summable a) (hb : ∀ n x, x ∈ s → ‖f (n+1) x-f n x‖ ≤ a n) :
    ∃ g : X → F, TendstoUniformlyOn f g atTop s ∧
      ∀ x ∈ s, ‖g x-f 0 x‖ ≤ ∑' n, a n := by
  let g : X → F := fun x => f 0 x+∑' n, (f (n+1) x-f n x)
  have ht := tendstoUniformlyOn_tsum_nat ha hb
  have htel (n : ℕ) (x : X) : ∑ k ∈ Finset.range n, (f (k+1) x-f k x) = f n x-f 0 x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; abel
  refine ⟨g,?_,?_⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with n hn x hx
    have hh := hn x hx
    rw [htel] at hh
    simp only [g,dist_eq_norm] at hh ⊢
    convert hh using 1
    congr 1
    abel
  · intro x hx
    have hn : Summable (fun n => ‖f (n+1) x-f n x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hb n x hx) ha
    simpa only [g,add_sub_cancel_left] using
      (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (fun n => hb n x hx) ha)

end RadialPower.SignedGreen


