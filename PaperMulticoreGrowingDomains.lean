import PaperMulticoreActualScale

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE

theorem shrinking_affine_balls_eventually_inside {ξ : ℕ→Plane} {δ : ℕ→ℝ}
    {a : Plane} (hξ : Tendsto ξ atTop (𝓝 a)) (hδ : Tendsto δ atTop (𝓝 0))
    (hδpos : ∀n,0<δ n) {r T : ℝ} (hr : 0<r) (hT : 0<T) :
    ∀ᶠn in atTop,∀y∈closedBall (0:Plane) T,ξ n+δ n • y∈ball a r := by
  have hloc := hξ.eventually (ball_mem_nhds a (half_pos hr))
  have hsmall := hδ.eventually (gt_mem_nhds (show (0:ℝ)<r/(2*T) by positivity))
  filter_upwards [hloc,hsmall] with n hn hm y hy
  have hyN : ‖y‖≤T := by simpa only [mem_closedBall,dist_zero_right] using hy
  have he : dist (ξ n+δ n • y) (ξ n)=δ n*‖y‖ := by
    simp only [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (hδpos n)]
  have hh := (lt_div_iff₀ (by positivity : 0<2*T)).mp hm
  apply mem_ball.mpr
  have ht := dist_triangle (ξ n+δ n • y) (ξ n) a
  rw [he] at ht
  have hl := mem_ball.mp hn
  have hmul := mul_le_mul_of_nonneg_left hyN (hδpos n).le
  nlinarith

theorem center_ball_eventually_inside {ξ : ℕ→Plane} {a : Plane}
    (hξ : Tendsto ξ atTop (𝓝 a)) {r : ℝ} (hr : 0<r) :
    ∀ᶠn in atTop,closedBall (ξ n) (r/2)⊆closedBall a r := by
  filter_upwards [hξ.eventually (ball_mem_nhds a (half_pos hr))] with n hn z hz
  have ht := dist_triangle z (ξ n) a
  exact mem_closedBall.mpr (by linarith [mem_closedBall.mp hz,mem_ball.mp hn])

end PlanarArxiv.Multicore
