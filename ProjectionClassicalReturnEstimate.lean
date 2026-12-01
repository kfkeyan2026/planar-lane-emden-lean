import ProjectionCompactHolderComposition
import ProjectionClassicalDomainPatch

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open Set Metric
open scoped Topology
namespace RadialPower.ProjectionBoundaryRegularity
open ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem ActualC2HolderBound.inter_open {α A : ℝ} {S U : Set E} {v : E → ℝ}
    (hU : IsOpen U) (hb : ActualC2HolderBound α S v A) :
    ActualC2HolderBound α (S ∩ U) v A := by
  refine ⟨hb.1.mono inter_subset_left,?_,?_⟩
  · intro x hx
    simpa only [fderivWithin_inter (hU.mem_nhds hx.2),
      iteratedFDerivWithin_inter_open hU hx.2] using hb.2.1 x hx.1
  · intro x hx y hy
    simpa only [fderivWithin_inter (hU.mem_nhds hx.2),fderivWithin_inter (hU.mem_nhds hy.2),
      iteratedFDerivWithin_inter_open hU hx.2,iteratedFDerivWithin_inter_open hU hy.2] using hb.2.2 x hx.1 y hy.1

/-- Fixed genuine C3 coordinates transfer the full actual value/gradient/
Hessian Holder bound to their image, including the closed boundary. -/
theorem classical_halfBall_return_uniform (T : E ≃ₜ E)
    (hT : ContDiff ℝ 3 T) (hTi : ContDiff ℝ 3 T.symm)
    {c : E} (hc : 0 ≤ c 1) {r : ℝ} (hr : 0 < r) {q : ℝ} (hq : 2 < q) :
    ∃ C : ℝ,0 < C ∧ ∀ (v : E → ℝ) (N : ℝ),0 ≤ N →
      ClassicalHalfBallC2Bound q c r v N →
      ActualC2HolderBound (1-2/q) (T '' (closedBall c r ∩ {x : E | 0 ≤ x 1}))
        (v ∘ T.symm) (C*N) := by
  let S : Set E := closedBall c r ∩ {x : E | 0 ≤ x 1}
  have hS : UniqueDiffOn ℝ S := (halfBall_geometry hc hr).2.2.2
  have hSc : IsCompact S := (isCompact_closedBall c r).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hU := diffeomorph_uniqueDiffOn_image T
    (hT.differentiable (by norm_num)) (hTi.differentiable (by norm_num)) hS
  have hmap : MapsTo T.symm (T '' S) S := by
    rintro x ⟨y,hy,rfl⟩
    simpa using hy
  have hq0 : 0 < q := by linarith
  have hα : 0 ≤ 1-2/q := by have := (div_lt_one hq0).2 hq; linarith
  have hα1 : 1-2/q ≤ 1 := by have := div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hq0.le; linarith
  obtain ⟨C,hC,hCb⟩ := compact_C3_actual_holder_comp (hSc.image T.continuous) hU hS hTi hmap hα hα1
  refine ⟨4*C,by positivity,?_⟩
  intro v N hN hv
  have h := hCb v (4*N) (by positivity) (hv.actual_bound hN)
  simpa only [mul_assoc,mul_comm,mul_left_comm] using h

/-- Restricting the returned true derivatives to the actual closed original
domain patch preserves them because the restriction is by an open set. -/
theorem classical_domain_patch_return_uniform (T : E ≃ₜ E)
    (hT : ContDiff ℝ 3 T) (hTi : ContDiff ℝ 3 T.symm)
    {Ω : Set E} {c : E} (hc : 0 ≤ c 1) {R r : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hdom : ∀ x ∈ ball c R,T x ∈ Ω ↔ 0 < x 1)
    {q : ℝ} (hq : 2 < q) :
    UniqueDiffOn ℝ (closure Ω ∩ (T '' ball c r)) ∧
    ∃ C : ℝ,0 < C ∧ ∀ (v : E → ℝ) (N : ℝ),0 ≤ N →
      ClassicalHalfBallC2Bound q c r v N →
      ActualC2HolderBound (1-2/q) (closure Ω ∩ (T '' ball c r)) (v ∘ T.symm) (C*N) := by
  let S : Set E := closedBall c r ∩ {x : E | 0 ≤ x 1}
  let U := T '' ball c r
  have hU : IsOpen U := T.isOpenMap _ isOpen_ball
  have he : closure Ω ∩ U = (T '' S) ∩ U := by
    apply Set.Subset.antisymm
    · rintro y ⟨hy,x,hx,rfl⟩
      refine ⟨⟨x,⟨ball_subset_closedBall hx,?_⟩,rfl⟩,⟨x,hx,rfl⟩⟩
      exact (chart_closed_domain_iff T hc (lt_trans hr hrR) hdom
        (ball_subset_ball hrR.le hx)).mp hy
    · rintro y ⟨⟨x,hx,rfl⟩,z,hz,hez⟩
      have hzx : z = x := T.injective hez
      subst z
      exact ⟨(chart_closed_domain_iff T hc (lt_trans hr hrR) hdom
        (ball_subset_ball hrR.le hz)).mpr hx.2,⟨x,hz,rfl⟩⟩
  have huniq := diffeomorph_uniqueDiffOn_image T
    (hT.differentiable (by norm_num)) (hTi.differentiable (by norm_num))
    (halfBall_geometry hc hr).2.2.2
  have huniq' : UniqueDiffOn ℝ (closure Ω ∩ U) := by
    rw [he]
    exact huniq.inter hU
  refine ⟨huniq',?_⟩
  obtain ⟨C,hC,hCb⟩ := classical_halfBall_return_uniform T hT hTi hc hr hq
  refine ⟨C,hC,?_⟩
  intro v N hN hv
  have h := (hCb v N hN hv).inter_open hU
  change ActualC2HolderBound (1-2/q) (closure Ω ∩ U) (v ∘ T.symm) (C*N)
  rw [he]
  exact h

end RadialPower.ProjectionBoundaryRegularity
