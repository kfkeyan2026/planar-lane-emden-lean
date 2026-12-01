import ProjectionClassicalReturnEstimate

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

open Set Metric
open scoped Topology

namespace RadialPower.SharpSchauder

open ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_halfBall_return_uniform (T : E ≃ₜ E)
    (hT : ContDiff ℝ 3 T) (hTi : ContDiff ℝ 3 T.symm)
    {c : E} (hc : 0 ≤ c 1) {r : ℝ} (hr : 0 < r)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : E → ℝ) (N : ℝ), 0 ≤ N →
      ActualC2HolderBound α (closedBall c r ∩ {x : E | 0 ≤ x 1}) v N →
      ActualC2HolderBound α
        (T '' (closedBall c r ∩ {x : E | 0 ≤ x 1}))
        (v ∘ T.symm) (C * N) := by
  let S : Set E := closedBall c r ∩ {x : E | 0 ≤ x 1}
  have hS : UniqueDiffOn ℝ S := (halfBall_geometry hc hr).2.2.2
  have hSc : IsCompact S := (isCompact_closedBall c r).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hU := diffeomorph_uniqueDiffOn_image T
    (hT.differentiable (by norm_num))
    (hTi.differentiable (by norm_num)) hS
  have hmap : MapsTo T.symm (T '' S) S := by
    rintro x ⟨y, hy, rfl⟩
    simpa using hy
  obtain ⟨C, hC, hCb⟩ := compact_C3_actual_holder_comp
    (hSc.image T.continuous) hU hS hTi hmap hα hα1
  refine ⟨C, hC, ?_⟩
  intro v N hN hv
  exact hCb v N hN hv

theorem actual_domain_patch_return_uniform (T : E ≃ₜ E)
    (hT : ContDiff ℝ 3 T) (hTi : ContDiff ℝ 3 T.symm)
    {Ω : Set E} {c : E} (hc : 0 ≤ c 1) {R r : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hdom : ∀ x ∈ ball c R, T x ∈ Ω ↔ 0 < x 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    UniqueDiffOn ℝ (closure Ω ∩ (T '' ball c r)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (v : E → ℝ) (N : ℝ), 0 ≤ N →
      ActualC2HolderBound α (closedBall c r ∩ {x : E | 0 ≤ x 1}) v N →
      ActualC2HolderBound α (closure Ω ∩ (T '' ball c r))
        (v ∘ T.symm) (C * N) := by
  let S : Set E := closedBall c r ∩ {x : E | 0 ≤ x 1}
  let U := T '' ball c r
  have hU : IsOpen U := T.isOpenMap _ isOpen_ball
  have he : closure Ω ∩ U = (T '' S) ∩ U := by
    apply Set.Subset.antisymm
    · rintro y ⟨hy, x, hx, rfl⟩
      refine ⟨⟨x, ⟨ball_subset_closedBall hx, ?_⟩, rfl⟩,
        ⟨x, hx, rfl⟩⟩
      exact (chart_closed_domain_iff T hc (lt_trans hr hrR) hdom
        (ball_subset_ball hrR.le hx)).mp hy
    · rintro y ⟨⟨x, hx, rfl⟩, z, hz, hez⟩
      have hzx : z = x := T.injective hez
      subst z
      exact ⟨(chart_closed_domain_iff T hc (lt_trans hr hrR) hdom
        (ball_subset_ball hrR.le hz)).mpr hx.2, ⟨x, hz, rfl⟩⟩
  have huniq := diffeomorph_uniqueDiffOn_image T
    (hT.differentiable (by norm_num))
    (hTi.differentiable (by norm_num))
    (halfBall_geometry hc hr).2.2.2
  have huniq' : UniqueDiffOn ℝ (closure Ω ∩ U) := by
    rw [he]
    exact huniq.inter hU
  refine ⟨huniq', ?_⟩
  obtain ⟨C, hC, hCb⟩ :=
    actual_halfBall_return_uniform T hT hTi hc hr hα hα1
  refine ⟨C, hC, ?_⟩
  intro v N hN hv
  have h := (hCb v N hN hv).inter_open hU
  change ActualC2HolderBound α (closure Ω ∩ U) (v ∘ T.symm) (C * N)
  rw [he]
  exact h

end RadialPower.SharpSchauder
