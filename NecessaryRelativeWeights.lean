import NecessaryActualSourceConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.LocalDefects
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem relative_weight_uniform {z : ℕ → E → ℝ} {Z : E → ℝ} {p : ℕ → ℝ}
    (hp : ∀ n, 0 < p n) (hpt : Tendsto p atTop atTop) {K : ℝ}
    (hZ : ContinuousOn Z (closedBall (0 : E) K))
    (hz : TendstoUniformlyOn z Z atTop (closedBall (0 : E) K)) :
    TendstoUniformlyOn (fun n x => 1+z n x/p n) (fun _ => (1 : ℝ)) atTop
      (closedBall (0 : E) K) := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : E) K).exists_bound_of_continuousOn hZ
  have hb := (uniformContinuous_norm.comp_tendstoUniformlyOn hz).eventually_forall_le
    (by linarith : B < B+1) hB
  have hl : Tendsto (fun n => (|B|+1)/p n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpt
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hb,hl.eventually (eventually_lt_nhds hε)] with n hn he
  intro x hx
  rw [Real.dist_eq,abs_sub_comm,add_sub_cancel_left,abs_div,abs_of_pos (hp n)]
  have hxB : |z n x| ≤ |B|+1 := (hn x hx).trans (by linarith [le_abs_self B])
  exact (div_le_div_of_nonneg_right hxB (hp n).le).trans_lt he

namespace PositiveLocalSequence
variable {D : PlanarPDE.Domain}

theorem actual_relative_weights_uniform (s : PositiveLocalSequence D)
    {U V : E → ℝ} (hU : Continuous U) (hV : Continuous V)
    (hu : ∀ K : ℝ, TendstoUniformlyOn s.U U atTop (closedBall (0 : E) K))
    (hv : ∀ K : ℝ, TendstoUniformlyOn s.V V atTop (closedBall (0 : E) K)) :
    ∀ K : ℝ,
      TendstoUniformlyOn (fun n x => 1+s.V n x/s.p n) (fun _ => (1 : ℝ)) atTop
        (closedBall (0 : E) K) ∧
      TendstoUniformlyOn (fun n x => 1+s.U n x/s.q n) (fun _ => (1 : ℝ)) atTop
        (closedBall (0 : E) K) := by
  intro K
  exact ⟨relative_weight_uniform s.p_pos s.p_tendsto hV.continuousOn (hv K),
    relative_weight_uniform s.q_pos s.q_tendsto hU.continuousOn (hu K)⟩

theorem relative_weighted_sources_integrable (s : PositiveLocalSequence D) (n : ℕ) :
    Integrable (fun x => (1+s.V n x/s.p n)*sourceU s n x) ∧
    Integrable (fun x => (1+s.U n x/s.q n)*sourceV s n x) := by
  obtain ⟨_,hi,hU,hV,_⟩ := actual_local_normalized_system (s.solution n)
    (s.p_pos n) (s.q_pos n) s.ρ_pos (s.δ_pos n) (s.A_pos n) (s.B_pos n)
    (s.local_interior n) (s.balance_u n) (s.balance_v n)
  have hcU : ContinuousOn (s.U n) (closedBall (0 : E) (s.radius n)) :=
    hU.continuousOn.mono hi
  have hcV : ContinuousOn (s.V n) (closedBall (0 : E) (s.radius n)) :=
    hV.continuousOn.mono hi
  have hfu : ContinuousOn (fun x => (1+s.V n x/s.p n)*s.f n x)
      (closedBall (0 : E) (s.radius n)) :=
    (continuousOn_const.add (hcV.div_const (s.p n))).mul (s.sources_continuous n).1
  have hgv : ContinuousOn (fun x => (1+s.U n x/s.q n)*s.g n x)
      (closedBall (0 : E) (s.radius n)) :=
    (continuousOn_const.add (hcU.div_const (s.q n))).mul (s.sources_continuous n).2
  have hiu : IntegrableOn (fun x => (1+s.V n x/s.p n)*s.f n x)
      (ball (0 : E) (s.radius n)) :=
    (hfu.integrableOn_compact (isCompact_closedBall (0 : E) (s.radius n))).mono_set
      ball_subset_closedBall
  have hiv : IntegrableOn (fun x => (1+s.U n x/s.q n)*s.g n x)
      (ball (0 : E) (s.radius n)) :=
    (hgv.integrableOn_compact (isCompact_closedBall (0 : E) (s.radius n))).mono_set
      ball_subset_closedBall
  constructor
  · apply (hiu.integrable_indicator measurableSet_ball).congr
    filter_upwards [] with x
    by_cases hx : x∈ball (0 : E) (s.radius n)
    · simp only [sourceU,indicator_of_mem hx]
    · simp only [sourceU,indicator_of_notMem hx,mul_zero]
  · apply (hiv.integrable_indicator measurableSet_ball).congr
    filter_upwards [] with x
    by_cases hx : x∈ball (0 : E) (s.radius n)
    · simp only [sourceV,indicator_of_mem hx]
    · simp only [sourceV,indicator_of_notMem hx,mul_zero]

theorem relative_weights_physical (s : PositiveLocalSequence D) (n : ℕ) (x : E) :
    1+s.U n x/s.q n = (s.solution n).u (s.ξ n+s.δ n • x)/s.A n ∧
    1+s.V n x/s.p n = (s.solution n).v (s.ξ n+s.δ n • x)/s.B n := by
  constructor
  · dsimp [U]
    field_simp [(s.A_pos n).ne',(s.q_pos n).ne']
    ring
  · dsimp [V]
    field_simp [(s.B_pos n).ne',(s.p_pos n).ne']
    ring

theorem relative_height_bounds_weights (s : PositiveLocalSequence D) {C : ℝ}
    (hheight : ∀ n x, x∈ball (s.ξ n) s.ρ →
      (s.solution n).u x/s.A n+(s.solution n).v x/s.B n ≤ C) :
    (∀ n x, sourceU s n x ≠ 0 → 0 ≤ 1+s.V n x/s.p n ∧ 1+s.V n x/s.p n ≤ C) ∧
    (∀ n x, sourceV s n x ≠ 0 → 0 ≤ 1+s.U n x/s.q n ∧ 1+s.U n x/s.q n ≤ C) := by
  have hb (n : ℕ) (x : E) (hx : x∈ball (0 : E) (s.radius n)) :
      0 < 1+s.U n x/s.q n ∧ 0 < 1+s.V n x/s.p n ∧
      (1+s.U n x/s.q n)+(1+s.V n x/s.p n) ≤ C := by
    have hpx : s.ξ n+s.δ n • x∈ball (s.ξ n) s.ρ := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        abs_of_pos (s.δ_pos n)]
      have hx' : ‖x‖ < s.ρ/s.δ n := by simpa only [mem_ball,dist_zero_right,radius] using hx
      have hh := (lt_div_iff₀ (s.δ_pos n)).mp hx'
      nlinarith only [hh]
    have hp := s.actual_normalized_pde n x (ball_subset_closedBall hx)
    refine ⟨hp.1,hp.2.1,?_⟩
    rw [(s.relative_weights_physical n x).1,(s.relative_weights_physical n x).2]
    exact hheight n _ hpx
  constructor
  · intro n x hn
    have hx : x∈ball (0 : E) (s.radius n) := by
      by_contra hx
      exact hn (by simp only [sourceU,indicator_of_notMem hx])
    have h := hb n x hx
    exact ⟨h.2.1.le,by linarith [h.1,h.2.2]⟩
  · intro n x hn
    have hx : x∈ball (0 : E) (s.radius n) := by
      by_contra hx
      exact hn (by simp only [sourceV,indicator_of_notMem hx])
    have h := hb n x hx
    exact ⟨h.1.le,by linarith [h.2.1,h.2.2]⟩

end PositiveLocalSequence
end RadialPower.LocalDefects
