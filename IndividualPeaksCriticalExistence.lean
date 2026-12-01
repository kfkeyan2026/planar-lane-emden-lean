import IndividualPeaksNegativeHessian

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Metric Filter
open scoped Topology
namespace RadialPower.IndividualPeaks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- A compact maximum is forced into the open ball by the actual negative
derivative of the gradient. No critical point is assumed. -/
theorem critical_exists_of_negative_hessian
    {f : E → ℝ} {G : E → E →L[ℝ] ℝ} {H : E → E →L[ℝ] E →L[ℝ] ℝ}
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hf : ∀x∈closedBall (0:E) r,HasFDerivAt f (G x) x)
    (hG : ∀x∈closedBall (0:E) r,HasFDerivAt G (H x) x)
    (hH : ∀x∈closedBall (0:E) r,∀v,H x v v ≤ -c*‖v‖^2)
    (hsmall : ‖G 0‖ ≤ c*r/2) :
    ∃x∈ball (0:E) r,G x=0 ∧ IsMaxOn f (closedBall 0 r) x ∧
      (∀y∈closedBall (0:E) r,y≠x→f y < f x) ∧
      (∀ᶠy in 𝓝[≠] x,f y < f x) ∧
      (∀y∈closedBall (0:E) r,G y=0→y=x) ∧
      ‖x‖ ≤ ‖G 0‖/c ∧ Function.Injective (H x) := by
  have h0 : (0:E)∈closedBall 0 r := mem_closedBall_self hr.le
  have hconv : Convex ℝ (closedBall (0:E) r) := convex_closedBall 0 r
  have hmax_inner {x:E} (hx:x∈closedBall (0:E) r)
      (hm:IsMaxOn f (closedBall 0 r) x) : x∈ball (0:E) r := by
    have hn : ‖x‖ ≤ r := by simpa only [mem_closedBall,dist_zero_right] using hx
    by_contra hnot
    have hn' : r ≤ ‖x‖ := by simpa only [mem_ball,dist_zero_right,not_lt] using hnot
    have he : ‖x‖=r := le_antisymm hn hn'
    have ht : (0:E)-x∈posTangentConeAt (closedBall (0:E) r) x :=
      sub_mem_posTangentConeAt_of_segment_subset (hconv.segment_subset hx h0)
    have hnon := hm.localize.hasFDerivWithinAt_nonpos (hf x hx).hasFDerivWithinAt ht
    have hpair := negative_hessian_gradient_pairing hconv hG hH h0 hx
    have hu : G 0 x ≤ ‖G 0‖*‖x‖ :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (G 0).le_opNorm x)
    simp only [zero_sub,map_neg] at hnon
    simp only [sub_zero,sub_apply] at hpair
    rw [he] at hpair hu
    have hs := mul_le_mul_of_nonneg_right hsmall hr.le
    nlinarith [sq_pos_of_pos hr]
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall (0:E) r).exists_isMaxOn ⟨0,h0⟩
    (fun y hy=>(hf y hy).continuousAt.continuousWithinAt)
  have hxi := hmax_inner hx hm
  have hnh : closedBall (0:E) r∈𝓝 x :=
    mem_of_superset (isOpen_ball.mem_nhds hxi) ball_subset_closedBall
  have hxc : G x=0 := (hm.isLocalMax hnh).hasFDerivAt_eq_zero (hf x hx)
  have huniq : ∀y∈closedBall (0:E) r,G y=0→y=x := fun y hy hyc=>
    critical_unique_of_negative_hessian hconv hc hG hH hy hx hyc hxc
  have hstrict : ∀y∈closedBall (0:E) r,y≠x→f y < f x := by
    intro y hy hne
    apply lt_of_le_of_ne (hm hy)
    intro he
    have hym : IsMaxOn f (closedBall (0:E) r) y := by
      intro z hz
      exact (hm hz).trans_eq he.symm
    have hyi := hmax_inner hy hym
    have hynh : closedBall (0:E) r∈𝓝 y :=
      mem_of_superset (isOpen_ball.mem_nhds hyi) ball_subset_closedBall
    exact hne (huniq y hy ((hym.isLocalMax hynh).hasFDerivAt_eq_zero (hf y hy)))
  refine ⟨x,hxi,hxc,hm,hstrict,?_,huniq,?_,negative_hessian_injective hc (hH x hx)⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hnh,self_mem_nhdsWithin] with y hy hne
    exact hstrict y hy hne
  · simpa only [sub_zero] using
      critical_displacement_of_negative_hessian hconv hc hG hH h0 hx hxc

/-- The existence theorem specialized to the genuine first and second
derivatives of a function which is C2 on a larger open ball. -/
theorem critical_exists_of_C2_negative_hessian
    {f : E → ℝ} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hf : ContDiffOn ℝ 2 f (ball (0:E) (2*r)))
    (hH : ∀x∈closedBall (0:E) r,∀v,
      (fderiv ℝ (fderiv ℝ f) x v) v ≤ -c*‖v‖^2)
    (hsmall : ‖fderiv ℝ f 0‖ ≤ c*r/2) :
    ∃x∈ball (0:E) r,fderiv ℝ f x=0 ∧ IsMaxOn f (closedBall 0 r) x ∧
      (∀y∈closedBall (0:E) r,y≠x→f y < f x) ∧
      (∀ᶠy in 𝓝[≠] x,f y < f x) ∧
      (∀y∈closedBall (0:E) r,fderiv ℝ f y=0→y=x) ∧
      ‖x‖ ≤ ‖fderiv ℝ f 0‖/c ∧
      Function.Injective (fderiv ℝ (fderiv ℝ f) x) := by
  have hC {x:E} (hx:x∈closedBall (0:E) r) : ContDiffAt ℝ 2 f x := by
    apply hf.contDiffAt (isOpen_ball.mem_nhds ?_)
    exact lt_of_le_of_lt (mem_closedBall.mp hx) (by linarith)
  apply critical_exists_of_negative_hessian hr hc
    (fun x hx=>(hC hx).differentiableAt (by norm_num) |>.hasFDerivAt)
    (fun x hx=>((hC hx).fderiv_right (show (1:WithTop ℕ∞)+1 ≤ 2 by norm_num)).differentiableAt
      (by norm_num) |>.hasFDerivAt) hH hsmall

end RadialPower.IndividualPeaks
