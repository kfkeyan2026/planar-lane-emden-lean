import LinearPoissonClassicalLimit
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.GroundStateEnergy
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A fixed continuous test function becomes its value at the limiting
center uniformly on every fixed rescaled ball. -/
theorem continuous_test_on_moving_core {ψ:E→ℝ} {a:E}
    (hψ:ContinuousAt ψ a) {ξ:ℕ→E} {δ:ℕ→ℝ}
    (hξ:Tendsto ξ atTop (𝓝 a)) (hδ:Tendsto δ atTop (𝓝 0)) (R:ℝ) :
    TendstoUniformlyOn (fun n y=>ψ (ξ n+δ n • y)) (fun _=>ψ a)
      atTop (closedBall 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨s,hs,hlocal⟩:=Metric.continuousAt_iff.mp hψ ε hε
  have ht:Tendsto (fun n=>dist (ξ n) a+|δ n| *max R 0) atTop (𝓝 0):=by
    simpa only [dist_self,abs_zero,zero_mul,add_zero] using
      (hξ.dist (tendsto_const_nhds (x:=a))).add (hδ.abs.mul_const (max R 0))
  filter_upwards [ht.eventually (gt_mem_nhds hs)] with n hn y hy
  have hny:‖y‖≤ max R 0:=(by simpa only [mem_closedBall,dist_zero_right] using hy : ‖y‖≤R).trans
    (le_max_left _ _)
  have hd:dist (ξ n+δ n • y) a<s:=by
    calc
      _ ≤dist (ξ n) a+‖δ n • y‖:=by
        simpa only [dist_eq_norm,add_sub_right_comm] using norm_add_le (ξ n-a) (δ n • y)
      _ ≤dist (ξ n) a+|δ n| *max R 0:=by
        rw [norm_smul,Real.norm_eq_abs]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hny (abs_nonneg _))
      _ <s:=hn
  simpa only [dist_comm] using hlocal hd

end PlanarArxiv.GroundStateEnergy
