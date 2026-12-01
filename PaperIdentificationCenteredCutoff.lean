import PaperIdentificationSmallCenterSource

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A centered physical regular error is extended to the whole rescaled
plane by a fixed physical cutoff. Both the global min(delta|y|,1) bound
and the true derivative at the center follow from physical data. -/
theorem centered_physical_cutoff {r δ B : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hB : 0 ≤ B)
    {f : Plane→ℝ} (hc : ContinuousOn f (ball 0 (3*r)))
    (hf : DifferentiableAt ℝ f 0) (h0 : f 0=0)
    (hd : ‖fderiv ℝ f 0‖ ≤ B)
    (hb : ∀x∈closedBall (0:Plane) (3*r), |f x| ≤ B*‖x‖) :
    ∃h:Plane→ℝ, Continuous h ∧ h 0=0 ∧ DifferentiableAt ℝ h 0 ∧
      (∀y, ‖y‖ ≤ 2*r/δ → h y=f (δ • y)) ∧
      (∀y, |h y| ≤ B*(1+3*r)*min (δ*‖y‖) 1) ∧
      ‖fderiv ℝ h 0‖ ≤ B*δ := by
  let χ : ContDiffBump (0:Plane) := ⟨2*r,5*r/2,by positivity,by linarith⟩
  let F : Plane→ℝ := fun x=>χ x*f x
  have hFc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x∈ball (0:Plane) (3*r)
    · exact χ.continuous.continuousAt.mul ((hc x hx).continuousAt (isOpen_ball.mem_nhds hx))
    · have hx' : 3*r ≤ ‖x‖ := by simpa only [mem_ball,dist_zero_right,not_lt] using hx
      have he : F =ᶠ[𝓝 x] (fun _=>0) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show 5*r/2 < ‖x‖ by linarith)] with y hy
        change χ y*f y=0
        rw [χ.zero_of_le_dist (by simpa only [dist_zero_right] using hy.le),zero_mul]
      exact continuousAt_const.congr_of_eventuallyEq he
  have hFeq : F =ᶠ[𝓝 (0:Plane)] f := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball (by exact mem_ball_self (by positivity))] with x hx
    change χ x*f x=f x
    simp only [hx,Pi.one_apply,one_mul]
  have hFD : DifferentiableAt ℝ F 0 := hf.congr_of_eventuallyEq hFeq
  let h : Plane→ℝ := fun y=>F (δ • y)
  have hs : HasFDerivAt (fun y:Plane=>δ • y) (δ • ContinuousLinearMap.id ℝ Plane) 0 :=
    (hasFDerivAt_id (𝕜:=ℝ) (0:Plane)).const_smul δ
  have hder : HasFDerivAt h ((fderiv ℝ f 0).comp (δ • ContinuousLinearMap.id ℝ Plane)) 0 := by
    have hFder : HasFDerivAt F (fderiv ℝ F 0) (δ • (0:Plane)) := by simpa using hFD.hasFDerivAt
    have he := hFder.comp (0:Plane) hs
    rw [hFeq.fderiv_eq] at he
    exact he
  refine ⟨h,hFc.comp (by fun_prop),?_,hder.differentiableAt,?_,?_,?_⟩
  · simp only [h,F,smul_zero,h0,mul_zero]
  · intro y hy
    have hxy : δ • y∈closedBall (0:Plane) (2*r) := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
      nlinarith [(le_div_iff₀ hδ).mp hy]
    change χ (δ • y)*f (δ • y)=_
    rw [χ.one_of_mem_closedBall hxy,one_mul]
  · intro y
    have hmin : 0 ≤ min (δ*‖y‖) 1 := le_min (by positivity) (by norm_num)
    by_cases hy : ‖δ • y‖ < 5*r/2
    · have hxy : δ • y∈closedBall (0:Plane) (3*r) := mem_closedBall.mpr (by
        simpa only [dist_zero_right] using (show ‖δ • y‖ ≤ 3*r by linarith))
      have hχ : |χ (δ • y)| ≤ 1 := by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
      have hfB := hb (δ • y) hxy
      have hnorm : ‖δ • y‖=δ*‖y‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
      have hsmall : |h y| ≤ B*(δ*‖y‖) := by
        change |χ (δ • y)*f (δ • y)| ≤ _
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right hχ (abs_nonneg _)).trans (by simpa only [one_mul,hnorm] using hfB)
      have hlarge : |h y| ≤ B*(3*r) := hsmall.trans (mul_le_mul_of_nonneg_left (by linarith [hy,hnorm]) hB)
      by_cases ht : δ*‖y‖ ≤ 1
      · rw [min_eq_left ht]
        exact hsmall.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
      · rw [min_eq_right (le_of_not_ge ht),mul_one]
        exact hlarge.trans (by nlinarith)
    · change |χ (δ • y)*f (δ • y)| ≤ _
      rw [χ.zero_of_le_dist (by simpa only [dist_zero_right] using le_of_not_gt hy),zero_mul,abs_zero]
      positivity
  · rw [hder.fderiv]
    calc
      _ ≤ ‖fderiv ℝ f 0‖*‖δ • ContinuousLinearMap.id ℝ Plane‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ B*δ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ,ContinuousLinearMap.norm_id, mul_one]
        exact mul_le_mul_of_nonneg_right hd hδ.le

end PlanarArxiv.Multicore
