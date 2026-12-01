import LinearWeakPoissonDistribution
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.ProjectedLinear
open ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual compact-ball uniform convergence passes through a genuine test
integral. Eventual measurability is enough; no early-term regularity is needed. -/
theorem uniform_ball_test_integral {R:ℝ} {F:ℕ→E→ℝ} {f t:E→ℝ}
    (hf:ContinuousOn f (closedBall 0 R)) (ht:Continuous t)
    (hm:∀ᶠn in atTop,AEStronglyMeasurable (F n) (volume.restrict (ball 0 R)))
    (hl:TendstoUniformlyOn F f atTop (closedBall 0 R)) :
    Tendsto (fun n=>∫x in ball (0:E) R,F n x*t x) atTop
      (𝓝 (∫x in ball (0:E) R,f x*t x)) := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn hf
  have hb : ∀ᶠn in atTop,∀x∈closedBall (0:E) R,‖F n x‖≤B+1 :=
    (uniformContinuous_norm.comp_tendstoUniformlyOn hl).eventually_forall_le
      (by linarith : B<B+1) hB
  have hi : Integrable (fun x:E=>(B+1)*‖t x‖) (volume.restrict (ball 0 R)) :=
    (continuous_memLp_two_bounded isOpen_ball isBounded_ball
      (continuous_const (y:=B+1))).integrable_mul
      (continuous_memLp_two_bounded isOpen_ball isBounded_ball ht.norm)
  apply tendsto_integral_filter_of_dominated_convergence (fun x:E=>(B+1)*‖t x‖)
    ?_ ?_ hi ?_
  · filter_upwards [hm] with n hn
    exact hn.mul ht.aestronglyMeasurable
  · filter_upwards [hb] with n hn
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hn x (ball_subset_closedBall hx)) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact (hl.tendsto_at (ball_subset_closedBall hx)).mul_const (t x)

end RadialPower.ProjectedLinear
