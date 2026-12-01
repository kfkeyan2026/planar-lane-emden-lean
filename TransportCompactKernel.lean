import TransportGreenRegularTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.Transport
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- True joint C2 on a compact moving tube gives a common centered transport
bound, with the spatial separation retained after differentiation. -/
theorem compact_tube_centered_transport {n : ℕ} {K : Set (Fin n → E)}
    (hK : IsCompact K) (i j : Fin n) {R : ℝ} (hR : 0 < R) (F : E×E → ℝ)
    (hF : ∀ ξ ∈ K, ∀ x ∈ closedBall (ξ i) R, ContDiffAt ℝ 2 F (x,ξ j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ ∈ K, ∀ x ∈ ball (ξ i) R,
    ∀ a b : E, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      |F (x,ξ j)-F (ξ i,ξ j)| ≤ C*‖x-ξ i‖ ∧
      HasDerivAt (fun t : ℝ => F (x+t • a,ξ j+t • b)-F (ξ i+t • a,ξ j+t • b))
        (fderiv ℝ F (x,ξ j) (a,b)-fderiv ℝ F (ξ i,ξ j) (a,b)) 0 ∧
      |fderiv ℝ F (x,ξ j) (a,b)-fderiv ℝ F (ξ i,ξ j) (a,b)| ≤ C*‖x-ξ i‖ := by
  let T : (Fin n → E)×E → E×E := fun z => (z.1 i+z.2,z.1 j)
  have hT : Continuous T :=
    (((continuous_apply i).comp continuous_fst).add continuous_snd).prodMk
      ((continuous_apply j).comp continuous_fst)
  let S := T '' (K ×ˢ closedBall (0:E) R)
  have hc : IsCompact S := (hK.prod (isCompact_closedBall (0:E) R)).image hT
  have hC2 : ∀ z ∈ S, ContDiffAt ℝ 2 F z := by
    rintro _ ⟨⟨ξ,y⟩,⟨hξ,hy⟩,rfl⟩
    apply hF ξ hξ
    simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hy
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn
    (fun z hz => ((hC2 z hz).continuousAt_fderiv (by norm_num)).continuousWithinAt)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn
    (fun z hz => ((show ContDiffAt ℝ 1 (fderiv ℝ F) z from
      (hC2 z hz).fderiv_right (by norm_num)).continuousAt_fderiv (by norm_num)).continuousWithinAt)
  let C := 1+|A|+|B|
  have hAC : A ≤ C := by dsimp [C]; linarith [le_abs_self A,abs_nonneg B]
  have hBC : B ≤ C := by dsimp [C]; linarith [le_abs_self B,abs_nonneg A]
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro ξ hξ x hx a b ha hb
  have hmem (y : E) (hy : y ∈ ball (ξ i) R) : (y,ξ j) ∈ S := by
    refine ⟨(ξ,y-ξ i),⟨hξ,?_⟩,?_⟩
    · simpa only [mem_closedBall,dist_eq_norm,sub_zero] using (ball_subset_closedBall hy)
    · dsimp [T]; congr 1; abel
  have hslice (y : E) : HasFDerivAt (fun z : E => (z,ξ j)) (ContinuousLinearMap.inl ℝ E E) y := by
    simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] using
      ((ContinuousLinearMap.inl ℝ E E).hasFDerivAt (x := y)).add_const (0,ξ j)
  have h0 (y : E) (hy : y ∈ ball (ξ i) R) :=
    (hC2 _ (hmem y hy)).differentiableAt (by norm_num)
  have h1 (y : E) (hy : y ∈ ball (ξ i) R) : DifferentiableAt ℝ (fderiv ℝ F) (y,ξ j) :=
    (show ContDiffAt ℝ 1 (fderiv ℝ F) (y,ξ j) from
      (hC2 _ (hmem y hy)).fderiv_right (by norm_num)).differentiableAt (by norm_num)
  have hval (y : E) (hy : y ∈ ball (ξ i) R) :
      ‖fderiv ℝ (fun z => F (z,ξ j)) y‖ ≤ C := by
    have hd := (h0 y hy).hasFDerivAt.comp y (hslice y)
    rw [show fderiv ℝ (fun z => F (z,ξ j)) y = _ from hd.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E E)).trans
        ((hA _ (hmem y hy)).trans hAC))
  have hder (y : E) (hy : y ∈ ball (ξ i) R) :
      ‖fderiv ℝ (fun z => fderiv ℝ F (z,ξ j)) y‖ ≤ C := by
    have hd := (h1 y hy).hasFDerivAt.comp y (hslice y)
    rw [show fderiv ℝ (fun z => fderiv ℝ F (z,ξ j)) y = _ from hd.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E E)).trans
        ((hB _ (hmem y hy)).trans hBC))
  have hξi : ξ i ∈ ball (ξ i) R := mem_ball_self hR
  have hv := (convex_ball (ξ i) R).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (fun y hy => ((h0 y hy).hasFDerivAt.comp y (hslice y)).differentiableAt) hval hξi hx
  have hd := (convex_ball (ξ i) R).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (fun y hy => ((h1 y hy).hasFDerivAt.comp y (hslice y)).differentiableAt) hder hξi hx
  refine ⟨hv,(kernel_translation_hasDerivAt (h0 x hx) a b).sub
    (kernel_translation_hasDerivAt (h0 (ξ i) hξi) a b),?_⟩
  have hab : ‖(a,b)‖ ≤ 1 := by simpa only [Prod.norm_def,max_le_iff] using And.intro ha hb
  exact ((fderiv ℝ F (x,ξ j)-fderiv ℝ F (ξ i,ξ j)).le_opNorm (a,b)).trans
    ((mul_le_mul_of_nonneg_left hab (norm_nonneg _)).trans
      (by simpa only [mul_one, Function.comp_def] using hd))

end RadialPower.Transport
