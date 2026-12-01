import LinearLocalC1Estimate
import LinearLocalRescaling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.NonlinearFixedPoint
open ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A universal scaled interior gradient estimate, proved from the actual
local Poisson estimate and the exact Frechet/Laplacian rescaling. Only the
value and scaled Laplacian are bounded in the assumptions. -/
theorem actual_scaled_interior_gradient_bound :
    ∃C:ℝ,0 < C ∧ ∀(u:E→ℝ) (ξ:E) (r M:ℝ),0 < r → 0 ≤ M →
      ContDiffOn ℝ 2 u (ball ξ (2*r)) →
      (∀x∈ball ξ r,|u x| ≤ M) →
      (∀x∈ball ξ r,r^2*|Laplacian.laplacian u x| ≤ M) →
      |u ξ|+r*‖fderiv ℝ u ξ‖ ≤ C*M := by
  obtain ⟨C,hC,hLocal⟩:=local_poisson_uniform_C1_modulus (R:=1) (a:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro u ξ r M hr hM hu hub hfb
  let v:E→ℝ:=fun y=>u (ξ+r•y)
  have hmap {R:ℝ} (hR:0 < R) : MapsTo (fun y:E=>ξ+r•y) (ball 0 R) (ball ξ (r*R)) := by
    intro y hy
    have hy':‖y‖ < R:=by simpa only [mem_ball,dist_zero_right] using hy
    simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      using mul_lt_mul_of_pos_left hy' hr
  have hv:ContDiffOn ℝ 2 v (ball 0 (2*(1:ℝ))):=by
    apply hu.comp (show ContDiffOn ℝ 2 (fun y:E=>ξ+r•y) (ball 0 (2*(1:ℝ))) from by fun_prop)
    simpa only [mul_comm r, mul_one] using hmap (show (0:ℝ) < 2 by norm_num)
  have hsmall (y:E) (hy:y∈ball (0:E) 1) : y∈ball (0:E) (2*(1:ℝ)):=
    ball_subset_ball (by norm_num) hy
  have hfc:ContinuousOn (fun y:E=>-Laplacian.laplacian v y) (ball (0:E) 1):=by
    intro y hy
    exact (((hv y (hsmall y hy)).contDiffAt (isOpen_ball.mem_nhds (hsmall y hy))).continuousAt_laplacian.neg).continuousWithinAt
  have hbv:∀y∈ball (0:E) 1,|v y| ≤ M:=by
    intro y hy
    apply hub
    simpa only [mul_one] using hmap (show (0:ℝ) < 1 by norm_num) hy
  have hfv:∀y∈ball (0:E) 1,|-Laplacian.laplacian v y| ≤ M:=by
    intro y hy
    rw [abs_neg]
    change |Laplacian.laplacian (fun y=>u (ξ+r•y)) y| ≤ M
    rw [laplacian_translate_rescale u ξ hr.ne',abs_mul,abs_of_nonneg (sq_nonneg r)]
    apply hfb
    simpa only [mul_one] using hmap (show (0:ℝ) < 1 by norm_num) hy
  have hfa:∀ᵐy ∂volume.restrict (ball (0:E) 1),|-Laplacian.laplacian v y| ≤ M:=by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    exact hfv y hy
  have hh:=(hLocal v (fun y=>-Laplacian.laplacian v y) hv
    (hfc.aestronglyMeasurable isOpen_ball.measurableSet) (fun _ _=>rfl) M hM hfa hbv).1
      0 (mem_closedBall_self (by norm_num))
  have hj:=DifferentialGeometry.Analysis.iteratedFDeriv_smul_comp_smul_of_ne_zero
    (fun x:E=>u (ξ+x)) r 1 hr.ne' one_ne_zero 1 (0:E)
  simp only [one_smul,one_mul,pow_one,iteratedFDeriv_comp_add_left,smul_zero,add_zero] at hj
  have hn:=congrArg norm hj
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hr,norm_iteratedFDeriv_one] at hn
  change ‖fderiv ℝ v 0‖=r*‖fderiv ℝ u ξ‖ at hn
  simpa only [hn,v,smul_zero,add_zero] using hh

end RadialPower.NonlinearFixedPoint
