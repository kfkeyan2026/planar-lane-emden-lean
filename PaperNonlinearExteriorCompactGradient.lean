import NonlinearInnerPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower.NonlinearFixedPoint
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A common interior-ball radius yields a common value and gradient
Holder estimate, even when the target set and source domain vary. -/
theorem interior_poisson_C1_holder_of_balls {R α : ℝ}
    (hR : 0<R) (hR1 : R≤1) (hα : 0<α) (hα1 : α<1) :
    ∃C>0,∀O S : Set E,IsOpen O → (∀x∈S,ball x (8*R)⊆O) →
      ∀u : E→ℝ,∀M : ℝ,0≤M → ContDiffOn ℝ 2 u O →
      (∀x∈O,|u x|≤M) → (∀x∈O,|Laplacian.laplacian u x|≤M) →
      (∀x∈S,|u x|+‖fderiv ℝ u x‖≤C*M) ∧
      ∀x∈S,∀y∈S,|u x-u y|+‖fderiv ℝ u x-fderiv ℝ u y‖≤C*M*dist x y^α := by
  obtain ⟨B,hB,hlocal⟩ := scaled_poisson_C1_holder hR hα hα1
  let C := 2*B+2*(B+1)/R^α
  have hRp : 0<R^α := Real.rpow_pos_of_pos hR _
  have hC : 0<C := by dsimp [C]; positivity
  have h2BC : 2*B≤C := le_add_of_nonneg_right (by positivity)
  have hBC : B≤C := (by linarith : B≤2*B).trans h2BC
  have hfarC : 2*(B+1)≤C*R^α := by
    dsimp [C]
    rw [add_mul,div_mul_cancel₀ _ hRp.ne']
    nlinarith [mul_nonneg hB.le hRp.le]
  refine ⟨C,hC,?_⟩
  intro O S hO hball u M hM hu hv hΔ
  have hmap (x : E) (hx : x∈S) : MapsTo (fun y:E=>x+(1:ℝ)•y) (ball 0 (8*R)) O := by
    intro y hy
    apply hball x hx
    simpa only [one_smul,mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hy
  have hl (x:E) (hx:x∈S) := hlocal u x (δ:=1) (M:=M) (by norm_num) hM hu
    (hmap x hx) hv (by simpa using hΔ)
  have hpt (x:E) (hx:x∈S) : |u x|+‖fderiv ℝ u x‖≤B*M := by
    simpa only [one_smul,add_zero,fderiv_comp_add_left] using
      (hl x hx).1 0 (mem_closedBall_self hR.le)
  refine ⟨fun x hx=>(hpt x hx).trans (mul_le_mul_of_nonneg_right hBC hM),?_⟩
  intro x hx y hy
  have hd : 0≤dist x y^α := Real.rpow_nonneg dist_nonneg _
  by_cases hnear : dist x y≤R
  · have hyR : y-x∈closedBall (0:E) R := by
      simpa only [mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero,norm_sub_rev] using hnear
    have hzero : (0:E)∈closedBall 0 R := mem_closedBall_self hR.le
    have hgrad : ‖fderiv ℝ u x-fderiv ℝ u y‖≤B*M*dist x y^α := by
      have hh := (hl x hx).2 0 hzero (y-x) hyR
      simpa only [one_smul,add_zero,add_sub_cancel,fderiv_comp_add_left,zero_sub,norm_neg,
        ←dist_eq_norm,dist_comm] using hh
    have hdiff (z:E) (hz:z∈closedBall (0:E) R) :
        DifferentiableAt ℝ (fun z=>u (x+z)) z := by
      have hRR : R<8*R := by linarith
      have hz8 : z∈ball (0:E) (8*R) := lt_of_le_of_lt hz hRR
      have hzO : x+z∈O := by simpa only [one_smul] using hmap x hx hz8
      exact ((hu _ hzO).contDiffAt (hO.mem_nhds hzO)).differentiableAt (by norm_num) |>.comp z
        (differentiableAt_id.const_add x)
    have hderiv (z:E) (hz:z∈closedBall (0:E) R) :
        ‖fderiv ℝ (fun z=>u (x+z)) z‖≤B*M := by
      have hh := (hl x hx).1 z hz
      simp only [one_smul] at hh
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans hh
    have hval : |u x-u y|≤B*M*dist x y := by
      have hh := (convex_closedBall (0:E) R).norm_image_sub_le_of_norm_fderiv_le hdiff hderiv hzero hyR
      simpa only [add_zero,add_sub_cancel,sub_zero,Real.norm_eq_abs,abs_sub_comm,
        ←dist_eq_norm,dist_comm,Real.dist_eq] using hh
    have hdp := Real.self_le_rpow_of_le_one dist_nonneg (hnear.trans hR1) hα1.le
    have hvp := hval.trans (mul_le_mul_of_nonneg_left hdp (mul_nonneg hB.le hM))
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2BC hM) hd
    nlinarith only [hgrad,hvp,hh]
  · have hpow : R^α≤dist x y^α := Real.rpow_le_rpow hR.le (le_of_not_ge hnear) hα.le
    have hval := abs_sub (u x) (u y)
    have hgrad := norm_sub_le (fderiv ℝ u x) (fderiv ℝ u y)
    have htotal : |u x-u y|+‖fderiv ℝ u x-fderiv ℝ u y‖≤2*(B+1)*M := by
      have h1:=hpt x hx
      have h2:=hpt y hy
      nlinarith
    have hh := mul_le_mul_of_nonneg_right
      (hfarC.trans (mul_le_mul_of_nonneg_left hpow hC.le)) hM
    calc
      _ ≤ 2*(B+1)*M := htotal
      _ ≤ (C*dist x y^α)*M := hh
      _ = _ := by ring

/-- The fixed-compact version chooses its radius before the solution. -/
theorem compact_interior_poisson_C1_holder {O S : Set E}
    (hO : IsOpen O) (hS : IsCompact S) (hSO : S⊆O)
    {α : ℝ} (hα : 0<α) (hα1 : α<1) :
    ∃C>0,∀u : E→ℝ,∀M : ℝ,0≤M → ContDiffOn ℝ 2 u O →
      (∀x∈O,|u x|≤M) → (∀x∈O,|Laplacian.laplacian u x|≤M) →
      (∀x∈S,|u x|+‖fderiv ℝ u x‖≤C*M) ∧
      ∀x∈S,∀y∈S,|u x-u y|+‖fderiv ℝ u x-fderiv ℝ u y‖≤C*M*dist x y^α := by
  obtain ⟨δ,hδ,hth⟩ := hS.exists_cthickening_subset_open hO hSO
  let R := min (δ/16) 1
  have hR : 0<R := lt_min (by positivity) (by norm_num)
  have hball (x:E) (hx:x∈S) : ball x (8*R)⊆O := by
    apply (ball_subset_ball ?_).trans
      ((ball_subset_thickening hx δ).trans ((thickening_subset_cthickening δ S).trans hth))
    have := min_le_left (δ/16) (1:ℝ)
    dsimp [R]
    linarith
  obtain ⟨C,hC,hb⟩ := interior_poisson_C1_holder_of_balls hR (min_le_right _ _) hα hα1
  exact ⟨C,hC,hb O S hO hball⟩

end PlanarArxiv.Construction
