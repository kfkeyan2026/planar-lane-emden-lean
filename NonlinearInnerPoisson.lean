import LinearLocalC1Estimate
import LinearLocalRescaling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.NonlinearFixedPoint
open ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem distance_plus_holder_bound {r R α:ℝ}
    (hr:0 ≤ r) (_hR:0 < R) (hrR:r ≤ 2*R) (hα:0 < α) (hα1:α < 1) :
    r+r^α ≤ (1+(2*R)^(1-α))*r^α := by
  by_cases hz:r=0
  · simp [hz,Real.zero_rpow (ne_of_gt hα)]
  have hr0:0 < r:=lt_of_le_of_ne hr (Ne.symm hz)
  have hp:r^(1-α) ≤ (2*R)^(1-α):=
    Real.rpow_le_rpow hr hrR (by linarith)
  have he:r^(1-α)*r^α=r:=by
    rw [←Real.rpow_add hr0]
    simp
  have hh:=mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hr α)
  rw [he] at hh
  nlinarith only [hh]

/-- Actual rescaled C1 and Holder estimates from bounded values and the
literal scaled Laplacian. The target ball retains its stated radius. -/
theorem scaled_poisson_C1_holder {R α:ℝ} (hR:0 < R) (hα:0 < α) (hα1:α < 1) :
    ∃C:ℝ,0 < C ∧ ∀{Ω:Set E} (u:E→ℝ) (ξ:E) {δ M:ℝ},
      0 < δ → 0 ≤ M → ContDiffOn ℝ 2 u Ω →
      MapsTo (fun y:E=>ξ+δ•y) (ball 0 (8*R)) Ω →
      (∀y∈Ω,|u y| ≤ M) →
      (∀y∈Ω,δ^2*|Laplacian.laplacian u y| ≤ M) →
      let v:=fun y:E=>u (ξ+δ•y)
      (∀y∈closedBall (0:E) R,|v y|+‖fderiv ℝ v y‖ ≤ C*M) ∧
      (∀y∈closedBall (0:E) R,∀z∈closedBall (0:E) R,
        ‖fderiv ℝ v y-fderiv ℝ v z‖ ≤ C*M*‖y-z‖^α) := by
  obtain ⟨C,hC,hLocal⟩:=local_poisson_uniform_C1_modulus (R:=4*R) (by positivity) hα hα1
  let B:=1+(2*R)^(1-α)
  have hB:1 ≤ B:=le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)
  refine ⟨C*B,by positivity,?_⟩
  intro Ω u ξ δ M hδ hM hu hmap hub hlap v
  have hv:ContDiffOn ℝ 2 v (ball 0 (2*(4*R))):=by
    apply hu.comp (show ContDiffOn ℝ 2 (fun y:E=>ξ+δ•y) (ball 0 (2*(4*R))) from by fun_prop)
    simpa only [show 2*(4*R)=8*R by ring] using hmap
  have hm:MapsTo (fun y:E=>ξ+δ•y) (ball 0 (4*R)) Ω:=
    fun y hy=>hmap (ball_subset_ball (by linarith) hy)
  have hfc:ContinuousOn (fun y:E=>-Laplacian.laplacian v y) (ball (0:E) (4*R)):=by
    intro y hy
    have hyl:y∈ball (0:E) (2*(4*R)):=ball_subset_ball (by linarith) hy
    exact (((hv y hyl).contDiffAt (isOpen_ball.mem_nhds hyl)).continuousAt_laplacian.neg).continuousWithinAt
  have hfb:∀ᵐy ∂volume.restrict (ball (0:E) (4*R)),|-Laplacian.laplacian v y| ≤ M:=by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    rw [abs_neg]
    change |Laplacian.laplacian (fun y=>u (ξ+δ•y)) y| ≤ M
    rw [laplacian_translate_rescale u ξ hδ.ne',abs_mul,abs_of_nonneg (sq_nonneg δ)]
    exact hlap _ (hm hy)
  have hh:=hLocal v (fun y=>-Laplacian.laplacian v y) hv
    (hfc.aestronglyMeasurable isOpen_ball.measurableSet) (fun _ _=>rfl) M hM hfb
    (fun y hy=>hub _ (hm hy))
  have hscale:4*R/4=R:=by ring
  rw [hscale] at hh
  constructor
  · intro y hy
    apply (hh.1 y hy).trans
    nlinarith only [mul_le_mul_of_nonneg_right hB (mul_nonneg hC.le hM)]
  · intro y hy z hz
    have hyR:‖y‖ ≤ R:=by simpa only [mem_closedBall,dist_zero_right] using hy
    have hzR:‖z‖ ≤ R:=by simpa only [mem_closedBall,dist_zero_right] using hz
    have hr:‖y-z‖ ≤ 2*R:=(norm_sub_le y z).trans (by linarith)
    have hb:=distance_plus_holder_bound (norm_nonneg _) hR hr hα hα1
    have hb':‖y-z‖+‖y-z‖^α ≤ B*‖y-z‖^α:=hb
    apply (hh.2 y hy z hz).trans
    nlinarith only [mul_le_mul_of_nonneg_left hb' (mul_nonneg hC.le hM)]

end RadialPower.NonlinearFixedPoint
