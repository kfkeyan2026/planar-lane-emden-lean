import NecessaryActualLimitBridges
import NecessaryAmplitudeLimits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace RadialPower.LocalDefects.PositiveLocalSequence
variable {D : PlanarPDE.Domain}

/-- The exact log formulas are consequences of the same actual PDE
prefactors, not additional sequence hypotheses. -/
theorem actual_amplitudes_from_scale_limits (s : PositiveLocalSequence D)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hqa : Tendsto (fun n => s.q n/s.logScale n) atTop (𝓝 a))
    (hpb : Tendsto (fun n => s.p n/s.logScale n) atTop (𝓝 b)) :
    Tendsto s.A atTop (𝓝 (Real.exp (2/a))) ∧
    Tendsto s.B atTop (𝓝 (Real.exp (2/b))) := by
  apply exact_log_amplitudes_limit s.p s.q s.logScale s.A s.B a b
    s.A_pos s.B_pos s.p_tendsto s.q_tendsto s.scales_diverge.1 ha hb hqa hpb
  · filter_upwards [s.p_tendsto.eventually (eventually_gt_atTop 1),
      s.q_tendsto.eventually (eventually_gt_atTop 1)] with n hp hq
    exact (exact_log_amplitudes hp hq (s.δ_pos n) (s.A_pos n) (s.B_pos n)
      (s.balance_u n) (s.balance_v n)).1
  · filter_upwards [s.p_tendsto.eventually (eventually_gt_atTop 1),
      s.q_tendsto.eventually (eventually_gt_atTop 1)] with n hp hq
    exact (exact_log_amplitudes hp hq (s.δ_pos n) (s.A_pos n) (s.B_pos n)
      (s.balance_u n) (s.balance_v n)).2

theorem actual_center_values_from_amplitudes (s : PositiveLocalSequence D)
    {A₀ B₀ U₀ V₀ : ℝ}
    (hA : Tendsto s.A atTop (𝓝 A₀)) (hB : Tendsto s.B atTop (𝓝 B₀))
    (hU : Tendsto (fun n => s.U n 0) atTop (𝓝 U₀))
    (hV : Tendsto (fun n => s.V n 0) atTop (𝓝 V₀)) :
    Tendsto (fun n => (s.solution n).u (s.ξ n)) atTop (𝓝 A₀) ∧
    Tendsto (fun n => (s.solution n).v (s.ξ n)) atTop (𝓝 B₀) := by
  have hUq := hU.div_atTop s.q_tendsto
  have hVp := hV.div_atTop s.p_tendsto
  constructor
  · have ht : Tendsto (fun n => s.A n*(1+s.U n 0/s.q n)) atTop (𝓝 A₀) := by
      simpa only [add_zero,mul_one] using hA.mul
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hUq)
    apply ht.congr
    intro n
    dsimp [U]
    simp only [smul_zero,add_zero]
    field_simp [(s.A_pos n).ne',(s.q_pos n).ne']
    ring
  · have ht : Tendsto (fun n => s.B n*(1+s.V n 0/s.p n)) atTop (𝓝 B₀) := by
      simpa only [add_zero,mul_one] using hB.mul
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hVp)
    apply ht.congr
    intro n
    dsimp [V]
    simp only [smul_zero,add_zero]
    field_simp [(s.B_pos n).ne',(s.p_pos n).ne']
    ring

end RadialPower.LocalDefects.PositiveLocalSequence
