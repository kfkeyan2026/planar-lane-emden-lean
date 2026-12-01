import PaperInteriorGradientDecay
import LinearLocalRescaling

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology
namespace PlanarArxiv.Concentration
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Difference quotients and the actual interior gradient estimate control
the true Hessian using only C² regularity of the solution and C¹ forcing.
In particular no third derivative of the solution is assumed. -/
theorem interior_hessian_bound_from_first_jets {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u f : Plane → ℝ),
      ContDiffOn ℝ 2 u (ball 0 (4*r)) →
      ContDiffOn ℝ 1 f (ball 0 (4*r)) →
      (∀ y ∈ ball (0:Plane) (4*r), Laplacian.laplacian u y = f y) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ y ∈ ball (0:Plane) (4*r), ‖fderiv ℝ u y‖ ≤ M) →
      (∀ y ∈ ball (0:Plane) (4*r), ‖fderiv ℝ f y‖ ≤ M) →
      ∀ x ∈ closedBall (0:Plane) r, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C*M := by
  obtain ⟨C,hC,hest⟩ := interior_gradient_bound_from_values (by linarith : 0 < r/2)
  refine ⟨C,hC,?_⟩
  intro u f hu hf hp M hM hDu hDf x hx
  have hxnorm : ‖x‖ ≤ r := by simpa only [mem_closedBall,dist_zero_right] using hx
  have hx4 : x ∈ ball (0:Plane) (4*r) := by
    simp only [mem_ball,dist_zero_right]
    linarith
  have huc (y) (hy : y ∈ ball (0:Plane) (4*r)) := hu.contDiffAt (isOpen_ball.mem_nhds hy)
  have hfc (y) (hy : y ∈ ball (0:Plane) (4*r)) := hf.contDiffAt (isOpen_ball.mem_nhds hy)
  apply ContinuousLinearMap.opNorm_le_of_ball (by norm_num : (0:ℝ) < 1) (mul_nonneg hC.le hM)
  intro e he
  have hen : ‖e‖ < 1 := by simpa only [mem_ball,dist_zero_right] using he
  have hbound : ∀ t : ℝ, 0 < t → t < r →
      ‖t⁻¹ • (fderiv ℝ u (x+t • e)-fderiv ℝ u x)‖ ≤ C*(M*‖e‖) := by
    intro t ht htr
    have hshift : ∀ y ∈ ball (0:Plane) (2*r), y+t • e ∈ ball (0:Plane) (4*r) := by
      intro y hy
      have hyn : ‖y‖ < 2*r := by simpa only [mem_ball,dist_zero_right] using hy
      have htn : ‖t • e‖ ≤ t := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
        exact mul_le_of_le_one_right ht.le hen.le
      simp only [mem_ball,dist_zero_right]
      exact (norm_add_le _ _).trans_lt (by linarith)
    have hsub : ball (0:Plane) (2*r) ⊆ ball 0 (4*r) := ball_subset_ball (by linarith)
    let w : Plane → ℝ := fun y => t⁻¹ * (u (y+t • e)-u y)
    have htrans : ContDiffOn ℝ 2 (fun y => u (y+t • e)) (ball 0 (2*r)) :=
      hu.comp (contDiff_id.add contDiff_const).contDiffOn hshift
    have hw : ContDiffOn ℝ 2 w (ball 0 (2*r)) :=
      contDiffOn_const.mul (htrans.sub (hu.mono hsub))
    have hdifference (g : Plane → ℝ)
        (hg : ∀ y ∈ ball (0:Plane) (4*r), DifferentiableAt ℝ g y)
        (hDg : ∀ y ∈ ball (0:Plane) (4*r), ‖fderiv ℝ g y‖ ≤ M)
        (y : Plane) (hy : y ∈ ball (0:Plane) (2*r)) :
        |t⁻¹ * (g (y+t • e)-g y)| ≤ M*‖e‖ := by
      have hh := (convex_ball (0:Plane) (4*r)).norm_image_sub_le_of_norm_fderiv_le
        hg hDg (hsub hy) (hshift y hy)
      have hd : ‖(y+t • e)-y‖ = t*‖e‖ := by
        simp only [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      rw [hd,Real.norm_eq_abs] at hh
      rw [abs_mul,abs_inv,abs_of_pos ht]
      calc
        t⁻¹ * |g (y+t • e)-g y| ≤ t⁻¹ * (M*(t*‖e‖)) := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr ht.le)
        _ = M*‖e‖ := by field_simp
    have hwval : ∀ y ∈ ball (0:Plane) (2*r), |w y| ≤ M*‖e‖ :=
      hdifference u (fun y hy => (huc y hy).differentiableAt (by norm_num)) hDu
    have hwlap : ∀ y ∈ ball (0:Plane) (2*r), |Laplacian.laplacian w y| ≤ M*‖e‖ := by
      intro y hy
      have htuc := htrans.contDiffAt (isOpen_ball.mem_nhds hy)
      have hbase := huc y (hsub hy)
      have hΔ : Laplacian.laplacian (fun z => u (z+t • e)) y = Laplacian.laplacian u (y+t • e) := by
        simpa only [one_smul,one_pow,one_mul,add_comm] using
          RadialPower.ProjectedLinear.laplacian_translate_rescale u (t • e) one_ne_zero y
      change |Laplacian.laplacian (t⁻¹ • (fun z => u (z+t • e)-u z)) y| ≤ _
      rw [laplacian_smul t⁻¹ (htuc.sub hbase),smul_eq_mul]
      change |t⁻¹ * Laplacian.laplacian ((fun z => u (z+t • e))-u) y| ≤ _
      rw [htuc.laplacian_sub hbase,hΔ,
        hp _ (hshift y hy),hp _ (hsub hy)]
      exact hdifference f (fun z hz => (hfc z hz).differentiableAt (by norm_num)) hDf y hy
    have hballs : ∀ z ∈ closedBall (0:Plane) r, ball z (2*(r/2)) ⊆ ball 0 (2*r) := by
      intro z hz y hy
      have hzn : ‖z‖ ≤ r := by simpa only [mem_closedBall,dist_zero_right] using hz
      have hyn : ‖y-z‖ < r := by simpa only [mem_ball,dist_eq_norm,two_mul,add_halves] using hy
      have hh := norm_add_le (y-z) z
      rw [sub_add_cancel] at hh
      simp only [mem_ball,dist_zero_right]
      linarith
    have hb := hest (ball 0 (2*r)) (closedBall 0 r) hballs w hw (M*‖e‖)
      (mul_nonneg hM (norm_nonneg e)) hwval hwlap x hx
    have hx2 : x ∈ ball (0:Plane) (2*r) := by
      simp only [mem_ball,dist_zero_right]
      linarith
    have hdtrans : HasFDerivAt (fun y => u (y+t • e)) (fderiv ℝ u (x+t • e)) x := by
      simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using
        ((huc _ (hshift x hx2)).differentiableAt (by norm_num)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).add_const (t • e))
    have hdw : fderiv ℝ w x = t⁻¹ • (fderiv ℝ u (x+t • e)-fderiv ℝ u x) := by
      exact ((hdtrans.sub ((huc x hx4).differentiableAt (by norm_num)).hasFDerivAt).const_mul t⁻¹).fderiv
    rwa [hdw] at hb
  have hline := (((huc x hx4).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.hasLineDerivAt e
  have hlim := hline.tendsto_slope_zero_right.norm
  have hb : ∀ᶠ t in 𝓝[>] (0:ℝ),
      ‖t⁻¹ • (fderiv ℝ u (x+t • e)-fderiv ℝ u x)‖ ≤ C*(M*‖e‖) := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hr)] with t ht htr
    exact hbound t ht htr
  simpa only [mul_assoc] using le_of_tendsto hlim hb

end PlanarArxiv.Concentration
