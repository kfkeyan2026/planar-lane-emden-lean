import PlaneLogBarrier

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter InnerProductSpace
open scoped Topology
noncomputable section

namespace PlaneLiouville

theorem annulus_log_comparison {f : Plane → ℝ}
    (hf : ContDiff ℝ 2 f) (hD : ∀ y, 0 ≤ Laplacian.laplacian f y)
    {a x : Plane} {c eps delta R : ℝ} (hd : 0 < delta)
    (hinner : ∀ y, ‖y-a‖=delta → f y ≤ c)
    (houter : ∀ y, ‖y-a‖=R → f y ≤ c+eps*(Real.log R-Real.log delta))
    (hxlo : delta < ‖x-a‖) (hxhi : ‖x-a‖ < R) :
    f x ≤ logBarrier a c eps delta x := by
  let s : Set Plane := {y | delta < ‖y-a‖ ∧ ‖y-a‖ < R}
  have hn : Continuous (fun y : Plane => ‖y-a‖) := (continuous_id.sub continuous_const).norm
  have hopen : IsOpen s := (isOpen_lt continuous_const hn).inter (isOpen_lt hn continuous_const)
  have hclosure : closure s ⊆ {y | delta ≤ ‖y-a‖ ∧ ‖y-a‖ ≤ R} := by
    apply closure_minimal
    · intro y hy
      exact ⟨hy.1.le,hy.2.le⟩
    · exact (isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const)
  have hcompact : IsCompact (closure s) :=
    (isCompact_closedBall a R).of_isClosed_subset isClosed_closure (by
      intro y hy
      simpa only [Metric.mem_closedBall,dist_eq_norm] using (hclosure hy).2)
  have hne : ∀ y ∈ closure s, y ≠ a := by
    intro y hy he
    have hh := (hclosure hy).1
    rw [he,sub_self,norm_zero] at hh
    linarith
  have hbcont : ContinuousOn (logBarrier a c eps delta) (closure s) :=
    fun y hy => (logBarrier_C2 (hne y hy) c eps delta).continuousAt.continuousWithinAt
  have hdif : ∀ y ∈ interior s,
      ContDiffAt ℝ 2 (fun z => f z-logBarrier a c eps delta z) y := by
    intro y hy
    exact hf.contDiffAt.sub (logBarrier_C2 (hne y (interior_subset_closure hy)) c eps delta)
  have hnon : ∀ y ∈ interior s,
      0 ≤ Laplacian.laplacian (fun z => f z-logBarrier a c eps delta z) y := by
    intro y hy
    have he := hne y (interior_subset_closure hy)
    change 0 ≤ Laplacian.laplacian (f-logBarrier a c eps delta) y
    rw [hf.contDiffAt.laplacian_sub (logBarrier_C2 he c eps delta),laplacian_logBarrier he]
    simpa only [sub_zero] using hD y
  have hbound : ∀ y ∈ frontier s, f y-logBarrier a c eps delta y ≤ 0 := by
    intro y hy
    have hc := hclosure hy.1
    have hnot : y ∉ s := by simpa only [hopen.interior_eq] using hy.2
    have hedge : ‖y-a‖=delta ∨ ‖y-a‖=R := by
      rcases lt_or_eq_of_le hc.1 with hl | hl
      · rcases lt_or_eq_of_le hc.2 with hu | hu
        · exact False.elim (hnot ⟨hl,hu⟩)
        · exact Or.inr hu
      · exact Or.inl hl.symm
    rcases hedge with he | he
    · have hh := hinner y he
      simp only [logBarrier,he,sub_self,mul_zero,add_zero]
      linarith
    · have hh := houter y he
      simp only [logBarrier,he]
      linarith
  have hh := DifferentialGeometry.Analysis.le_of_laplacian_nonneg_of_le_frontier hcompact
    (hf.continuous.continuousOn.sub hbcont).upperSemicontinuousOn hdif hnon hbound
    x (subset_closure (show x ∈ s from ⟨hxlo,hxhi⟩))
  change f x-logBarrier a c eps delta x ≤ 0 at hh
  linarith

end PlaneLiouville

#print axioms PlaneLiouville.annulus_log_comparison

