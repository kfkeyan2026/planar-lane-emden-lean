import NecessaryTruncatedSources
import NecessaryLocalSourceConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.LocalDefects
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem truncated_ordinary_power_uniform
    {p R : ℕ → ℝ} {z : ℕ → E → ℝ} {V : E → ℝ}
    (hp : Tendsto p atTop atTop) (hR : Tendsto R atTop atTop)
    (hbase : ∀ n x, x∈ball (0 : E) (R n) → 0 ≤ 1+z n x/p n)
    {K : ℝ} (hV : ContinuousOn V (closedBall (0 : E) K))
    (hz : TendstoUniformlyOn z V atTop (closedBall (0 : E) K)) :
    TendstoUniformlyOn
      (fun n => (ball (0 : E) (R n)).indicator (fun x => (1+z n x/p n)^(p n)))
      (fun x => Real.exp (V x)) atTop (closedBall (0 : E) K) := by
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0 : E) K).exists_bound_of_continuousOn hV
  have hVA : ∀ x∈closedBall (0 : E) K, |V x| ≤ |A| := by
    intro x hx
    exact (hA x hx).trans (le_abs_self A)
  have hi : ∀ᶠ n in atTop, closedBall (0 : E) K ⊆ ball (0 : E) (R n) := by
    filter_upwards [hR.eventually (eventually_gt_atTop K)] with n hn
    exact closedBall_subset_ball hn
  have hb : ∀ᶠ n in atTop, ∀ x∈closedBall (0 : E) K, 0 ≤ 1+z n x/p n :=
    hi.mono (fun n hn x hx => hbase n x (hn hx))
  have hl := local_ordinary_power_source_convergence (abs_nonneg A) hVA hp hb
    (fun ε hε => by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hz ε hε] with n hn
      intro x hx
      simpa only [Real.dist_eq,abs_sub_comm] using hn x hx)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hl ε hε,hi] with n hn hin
  intro x hx
  rw [indicator_of_mem (hin hx)]
  simpa only [Real.dist_eq,abs_sub_comm] using hn x hx

/-- Uniform convergence on a fixed compact ball yields both an eventual
bound and convergence of the genuine finite-volume integrals. -/
theorem closed_ball_uniform_integrals
    {f : ℕ → E → ℝ} {F : E → ℝ} {K : ℝ}
    (hm : ∀ n, Measurable (f n)) (hF : ContinuousOn F (closedBall (0 : E) K))
    (hu : TendstoUniformlyOn f F atTop (closedBall (0 : E) K)) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ x∈closedBall (0 : E) K, ‖f n x‖ ≤ C) ∧
    Tendsto (fun n => ∫ x in closedBall (0 : E) K, f n x) atTop
      (𝓝 (∫ x in closedBall (0 : E) K, F x)) := by
  let : IsFiniteMeasure (volume.restrict (closedBall (0 : E) K)) :=
    isFiniteMeasure_restrict.mpr isBounded_closedBall.measure_lt_top.ne
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : E) K).exists_bound_of_continuousOn hF
  have hb : ∀ᶠ n in atTop, ∀ x∈closedBall (0 : E) K, ‖f n x‖ ≤ B+1 :=
    (uniformContinuous_norm.comp_tendstoUniformlyOn hu).eventually_forall_le
      (by linarith : B < B+1) hB
  refine ⟨⟨|B|+1,by positivity,hb.mono (fun n hn x hx =>
    (hn x hx).trans (by linarith [le_abs_self B]))⟩,?_⟩
  apply tendsto_integral_filter_of_norm_le_const
    (Filter.Eventually.of_forall (fun n => (hm n).aestronglyMeasurable.restrict))
  · refine ⟨B+1,?_⟩
    filter_upwards [hb] with n hn
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    exact hn x hx
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    exact hu.tendsto_at hx

namespace PositiveLocalSequence
variable {D : PlanarPDE.Domain}

theorem actual_sources_locally_uniform (s : PositiveLocalSequence D)
    {U V : E → ℝ} (hU : Continuous U) (hV : Continuous V)
    (hu : ∀ K : ℝ, TendstoUniformlyOn s.U U atTop (closedBall (0 : E) K))
    (hv : ∀ K : ℝ, TendstoUniformlyOn s.V V atTop (closedBall (0 : E) K)) :
    ∀ K : ℝ,
      TendstoUniformlyOn s.sourceU (fun x => Real.exp (V x)) atTop (closedBall (0 : E) K) ∧
      TendstoUniformlyOn s.sourceV (fun x => Real.exp (U x)) atTop (closedBall (0 : E) K) := by
  intro K
  constructor
  · exact truncated_ordinary_power_uniform s.p_tendsto s.scales_diverge.2.1
      (fun n x hx => (s.actual_normalized_pde n x (ball_subset_closedBall hx)).2.1.le)
      hV.continuousOn (hv K)
  · exact truncated_ordinary_power_uniform s.q_tendsto s.scales_diverge.2.1
      (fun n x hx => (s.actual_normalized_pde n x (ball_subset_closedBall hx)).1.le)
      hU.continuousOn (hu K)

theorem actual_closed_ball_integral_limits (s : PositiveLocalSequence D)
    {U V : E → ℝ} (hU : Continuous U) (hV : Continuous V)
    (hu : ∀ K : ℝ, TendstoUniformlyOn s.U U atTop (closedBall (0 : E) K))
    (hv : ∀ K : ℝ, TendstoUniformlyOn s.V V atTop (closedBall (0 : E) K)) :
    ∀ K : ℝ,
      Tendsto (fun n => ∫ x in closedBall (0 : E) K, sourceU s n x) atTop
        (𝓝 (∫ x in closedBall (0 : E) K, Real.exp (V x))) ∧
      Tendsto (fun n => ∫ x in closedBall (0 : E) K, sourceV s n x) atTop
        (𝓝 (∫ x in closedBall (0 : E) K, Real.exp (U x))) := by
  intro K
  have ht := s.actual_sources_locally_uniform hU hV hu hv K
  exact ⟨(closed_ball_uniform_integrals (fun n => (s.truncated_sources_measurable n).1)
    (Real.continuous_exp.comp hV).continuousOn ht.1).2,
    (closed_ball_uniform_integrals (fun n => (s.truncated_sources_measurable n).2)
    (Real.continuous_exp.comp hU).continuousOn ht.2).2⟩

end PositiveLocalSequence
end RadialPower.LocalDefects
